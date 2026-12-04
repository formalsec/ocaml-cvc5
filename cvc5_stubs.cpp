/* SPDX-License-Identifier: MIT */
/* Copyright (C) 2024-2025 formalsec */
/* Written by Joao Pereira */

#include <caml/mlvalues.h>
#include <caml/alloc.h>
#include <caml/memory.h>
#include <caml/fail.h>
#include <caml/custom.h>
#include <caml/callback.h>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <algorithm>
#include <functional>
#include <limits>
#include <memory>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_map>
#include <utility>

#include <cvc5/cvc5.h>

/* Raise the exception registered by cvc5.ml as [cvc5Exception], i.e.
   Cvc5.Error.  Falling back to Failure keeps the bindings usable when the
   module has not been initialised (e.g. from a custom toplevel). */
[[noreturn]] static void raise_cvc5_error(const char* msg)
{
  const value* exn = caml_named_value("cvc5Exception");
  const char* text = (msg == nullptr) ? "unknown cvc5 error" : msg;
  if (exn == nullptr) caml_failwith(text);
  caml_raise_with_string(*exn, text);
}

#define CVC5_TRY_CATCH_BEGIN \
  try                            \
  {
#define CVC5_TRY_CATCH_END \
  }                            \
  catch (const cvc5::CVC5ApiException& e) { raise_cvc5_error(e.what()); } \
  catch (const std::exception& e) { raise_cvc5_error(e.what()); } \
  catch (...) { raise_cvc5_error("unknown C++ exception in cvc5 bindings"); }

/* Convert an OCaml string without stopping at embedded NUL bytes. */
static std::string ocaml_string(value s)
{
  return std::string(String_val(s), caml_string_length(s));
}

/* Argument checks throw C++ exceptions, so that CVC5_TRY_CATCH_END raises
   Cvc5.Error only after the C++ locals of the stub have been destroyed.
   They must only be called inside a CVC5_TRY_CATCH block.

   std::runtime_error is used instead of std::invalid_argument because OCaml's
   <caml/fail.h> (on 4.x) defines `invalid_argument` as a macro alias for
   `caml_invalid_argument`; that macro also rewrites the class name inside
   <stdexcept>, producing a bogus `std::caml_invalid_argument` and a link
   error. */

/* Validate an OCaml [int] that is passed to a C++ uint32_t parameter. */
static uint32_t checked_uint32(intnat n, const char* what)
{
  if (n < 0 || static_cast<uint64_t>(n) > 0xffffffffu)
    throw std::runtime_error(what);
  return static_cast<uint32_t>(n);
}

/* Bit-vector widths must be strictly positive. */
static uint32_t checked_bv_size(intnat n)
{
  if (n <= 0 || static_cast<uint64_t>(n) > 0xffffffffu)
    throw std::runtime_error("bit-vector size must be a positive 32-bit integer");
  return static_cast<uint32_t>(n);
}

/* cvc5 strings only support code points below this bound
   (cvc5::internal::String::num_codes()). */
static const uint32_t cvc5_num_codes = 0x30000;

/* Decode UTF-8 into Unicode code points.  OCaml strings are byte strings;
   interpreting them as UTF-8 gives the behaviour users expect for string
   terms, while ASCII input is unchanged.  Overlong encodings, surrogates and
   code points cvc5 cannot represent are rejected. */
static std::u32string utf8_to_u32(const std::string& s)
{
  static const uint32_t min_cp[] = { 0, 0x80, 0x800, 0x10000 };
  std::u32string out;
  size_t i = 0;
  while (i < s.size()) {
    unsigned char c = static_cast<unsigned char>(s[i++]);
    uint32_t cp;
    int extra;
    if (c < 0x80) {
      cp = c;
      extra = 0;
    } else if ((c & 0xe0) == 0xc0) {
      cp = c & 0x1f;
      extra = 1;
    } else if ((c & 0xf0) == 0xe0) {
      cp = c & 0x0f;
      extra = 2;
    } else if ((c & 0xf8) == 0xf0) {
      cp = c & 0x07;
      extra = 3;
    } else {
      throw std::runtime_error("Term.mk_string: invalid UTF-8 string");
    }
    if (i + static_cast<size_t>(extra) > s.size())
      throw std::runtime_error("Term.mk_string: truncated UTF-8 string");
    for (int j = 0; j < extra; j++) {
      unsigned char cc = static_cast<unsigned char>(s[i++]);
      if ((cc & 0xc0) != 0x80)
        throw std::runtime_error("Term.mk_string: invalid UTF-8 string");
      cp = (cp << 6) | (cc & 0x3f);
    }
    if (cp < min_cp[extra])
      throw std::runtime_error("Term.mk_string: overlong UTF-8 encoding");
    if (cp >= 0xd800 && cp <= 0xdfff)
      throw std::runtime_error("Term.mk_string: invalid Unicode code point");
    if (cp >= cvc5_num_codes)
      throw std::runtime_error(
        "Term.mk_string: cvc5 only supports code points below U+30000");
    out.push_back(static_cast<char32_t>(cp));
  }
  return out;
}

/* For [~useEscSequences:true]: decode the UTF-8 input and re-encode every
   non-ASCII code point as an SMT-LIB \u{...} escape, then let cvc5 process
   the escapes.  A non-ASCII character can never be part of an escape
   sequence, and cvc5 keeps malformed escapes literally, so this does not
   change how the escapes already in the input are read. */
static std::string utf8_to_escaped_ascii(const std::string& s)
{
  std::string out;
  out.reserve(s.size());
  char buf[16];
  for (char32_t cp : utf8_to_u32(s)) {
    if (cp < 0x80) {
      out.push_back(static_cast<char>(cp));
    } else {
      snprintf(buf, sizeof buf, "\\u{%x}", static_cast<unsigned>(cp));
      out += buf;
    }
  }
  return out;
}

/* Encode one Unicode code point as UTF-8. */
static void append_utf8(std::string& out, uint32_t cp)
{
  if (cp <= 0x7f) {
    out.push_back(static_cast<char>(cp));
  } else if (cp <= 0x7ff) {
    out.push_back(static_cast<char>(0xc0 | (cp >> 6)));
    out.push_back(static_cast<char>(0x80 | (cp & 0x3f)));
  } else if (cp <= 0xffff) {
    out.push_back(static_cast<char>(0xe0 | (cp >> 12)));
    out.push_back(static_cast<char>(0x80 | ((cp >> 6) & 0x3f)));
    out.push_back(static_cast<char>(0x80 | (cp & 0x3f)));
  } else {
    out.push_back(static_cast<char>(0xf0 | (cp >> 18)));
    out.push_back(static_cast<char>(0x80 | ((cp >> 12) & 0x3f)));
    out.push_back(static_cast<char>(0x80 | ((cp >> 6) & 0x3f)));
    out.push_back(static_cast<char>(0x80 | (cp & 0x3f)));
  }
}

/* Memory is only released by the GC finalizers, so blocks report the memory
   they keep alive outside the OCaml heap; this makes the GC collect them
   sooner.  Terms, sorts, ops and results are small handles; a TermManager or
   a Solver owns far more. */
static const mlsize_t light_custom_mem = 64;
static const mlsize_t heavy_custom_mem = 1 << 20;

/* Allocate a custom block and construct its payload from [args].  Callers
   build the cvc5 object first and pass it in: the payload constructors only
   copy it and cannot throw, so a failing cvc5 call never leaves behind a
   half-initialised block whose finalizer would run on garbage. */
template <typename T, typename... Args>
static value alloc_payload(struct custom_operations* ops, Args&&... args)
{
  value v = caml_alloc_custom_mem(ops, sizeof(T), light_custom_mem);
  new (Data_custom_val(v)) T(std::forward<Args>(args)...);
  return v;
}

/* Finalizer for payloads that do not reference a TermManager.  Values are
   only ever destroyed by the GC, so each finalizer runs exactly once. */
template <typename T>
static void payload_delete(value v)
{
  reinterpret_cast<T*>(Data_custom_val(v))->~T();
}

/*============================================================================
 *                              Term Manager
 ============================================================================*/

struct ConstKeyHash {
  size_t operator()(const std::pair<std::string, cvc5::Sort>& k) const
  {
    size_t h = std::hash<std::string>{}(k.first);
    return h ^ (std::hash<cvc5::Sort>{}(k.second) + 0x9e3779b9 + (h << 6) + (h >> 2));
  }
};

struct TermManagerHandle {
  cvc5::TermManager* tm;
  std::atomic<unsigned long> rc;
  /* Constants are cached because cvc5 >= 1.4 always returns a fresh term
     from mkConst, even for the same symbol.  The key is the name and the
     sort itself: sort names are not unique (e.g. two uninterpreted sorts
     created with the same name are distinct). */
  std::unordered_map<std::pair<std::string, cvc5::Sort>, cvc5::Term, ConstKeyHash>
    const_map;
};

#define TermManager_handle_val(v) (*(TermManagerHandle**)Data_custom_val(v))

static TermManagerHandle* tm_handle(value v)
{
  return TermManager_handle_val(v);
}

#define TermManager_val(v) (tm_handle(v)->tm)

static TermManagerHandle* acquire_tm(TermManagerHandle* handle)
{
  if (handle != nullptr) handle->rc.fetch_add(1, std::memory_order_acq_rel);
  return handle;
}

static void release_tm(TermManagerHandle* handle)
{
  if (handle == nullptr) return;
  if (handle->rc.fetch_sub(1, std::memory_order_acq_rel) == 1) {
    handle->const_map.clear();
    delete handle->tm;
    delete handle;
  }
}

static int compare_ptrs(const void* pt1, const void* pt2) {
  if (pt1 == pt2) return 0;
  return std::less<const void*>()(pt1, pt2) ? -1 : +1;
}

static int cvc5_tm_compare(value v1, value v2){
  return compare_ptrs(TermManager_handle_val(v1), TermManager_handle_val(v2));
}

static intnat cvc5_tm_hash(value v){
  return (intnat)TermManager_handle_val(v);
}

static void delete_tm(value v) {
  release_tm(TermManager_handle_val(v));
}

static struct custom_operations term_manager_operations =
{
   "cvc5.term_manager",
   &delete_tm,
   cvc5_tm_compare,
   cvc5_tm_hash,
   custom_serialize_default,
   custom_deserialize_default,
   custom_compare_ext_default,
   custom_fixed_length_default
};

/*============================================================================
 *                              Solver
 ============================================================================*/

/* A solver keeps the TermManager that produced it alive, so that terms and
   sorts derived from the solver remain valid even if the OCaml TermManager
   value is collected first. */
struct SolverHandle {
  cvc5::Solver* solver;
  TermManagerHandle* tm;
};

#define Solver_handle_val(v) ((SolverHandle*)Data_custom_val(v))
#define Solver_val(v) (Solver_handle_val(v)->solver)
#define Solver_tm_val(v) (Solver_handle_val(v)->tm)

static void solver_delete (value vt)
{
  SolverHandle* handle = Solver_handle_val(vt);
  delete handle->solver;
  release_tm(handle->tm);
}

static struct custom_operations solver_operations =
{
   "cvc5.solver",
   &solver_delete,
   custom_compare_default,
   custom_hash_default,
   custom_serialize_default,
   custom_deserialize_default,
   custom_compare_ext_default,
   custom_fixed_length_default
};

/*============================================================================
 *                    Term, Sort, Op and Grammar payloads
 ============================================================================*/

/* Terms, sorts, ops and grammars reference nodes owned by the NodeManager of
   their TermManager, so each one holds a reference on it.  The reference is
   dropped by [managed_delete] only after the cvc5 object has been destroyed,
   so that destroying the manager cannot invalidate a node that is still
   being released. */
template <typename T>
class Managed : public T {
public:
  Managed(const T& t, TermManagerHandle* handle)
      : T(t), manager(acquire_tm(handle)) {}
  Managed(const Managed&) = delete;
  Managed& operator=(const Managed&) = delete;
  TermManagerHandle* getManager() const { return manager; }
private:
  TermManagerHandle* manager;
};

typedef Managed<cvc5::Term> Term;
typedef Managed<cvc5::Sort> Sort;
typedef Managed<cvc5::Op> Op;
typedef Managed<cvc5::Grammar> Grammar;
typedef cvc5::Result Result;
typedef cvc5::SynthResult SynthResult;

#define Term_val(v) ((Term*)Data_custom_val(v))
#define Sort_val(v) ((Sort*)Data_custom_val(v))
#define OP_val(v) ((Op*)Data_custom_val(v))
#define Grammar_val(v) ((Grammar*)Data_custom_val(v))
#define Result_val(v) ((Result*)Data_custom_val(v))
#define Synthresult_val(v) ((SynthResult*)Data_custom_val(v))

template <typename T>
static void managed_delete(value v)
{
  T* obj = reinterpret_cast<T*>(Data_custom_val(v));
  TermManagerHandle* manager = obj->getManager();
  obj->~T();
  release_tm(manager);
}

#define CVC5_CUSTOM_OPS(ident, name, finalize) \
  static struct custom_operations ident =      \
  {                                            \
    name,                                      \
    finalize,                                  \
    custom_compare_default,                    \
    custom_hash_default,                       \
    custom_serialize_default,                  \
    custom_deserialize_default,                \
    custom_compare_ext_default,                \
    custom_fixed_length_default                \
  };

CVC5_CUSTOM_OPS(term_operations, "cvc5.term", &managed_delete<Term>)
CVC5_CUSTOM_OPS(sort_operations, "cvc5.sort", &managed_delete<Sort>)
CVC5_CUSTOM_OPS(op_operations, "cvc5.op", &managed_delete<Op>)
CVC5_CUSTOM_OPS(grammar_operations, "cvc5.grammar", &managed_delete<Grammar>)
CVC5_CUSTOM_OPS(result_operations, "cvc5.result", &payload_delete<Result>)
CVC5_CUSTOM_OPS(synthresult_operations, "cvc5.synthresult",
                &payload_delete<SynthResult>)

static value make_term(const cvc5::Term& t, TermManagerHandle* manager)
{
  return alloc_payload<Term>(&term_operations, t, manager);
}

static value make_sort(const cvc5::Sort& s, TermManagerHandle* manager)
{
  return alloc_payload<Sort>(&sort_operations, s, manager);
}

static value make_op(const cvc5::Op& o, TermManagerHandle* manager)
{
  return alloc_payload<Op>(&op_operations, o, manager);
}

static value make_grammar(const cvc5::Grammar& g, TermManagerHandle* manager)
{
  return alloc_payload<Grammar>(&grammar_operations, g, manager);
}

static value make_result(const cvc5::Result& r)
{
  return alloc_payload<Result>(&result_operations, r);
}

static value make_synth_result(const cvc5::SynthResult& r)
{
  return alloc_payload<SynthResult>(&synthresult_operations, r);
}

extern "C"
{

/*============================================================================
 *                              Stubs
 ============================================================================*/

CAMLprim value ocaml_cvc5_stub_new_solver(value v){
  CAMLparam1(v);
  CAMLlocal1(r);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* tm = tm_handle(v);
  std::unique_ptr<cvc5::Solver> solver(new cvc5::Solver(*tm->tm));
  r = caml_alloc_custom_mem(&solver_operations, sizeof(SolverHandle),
                            heavy_custom_mem);
  SolverHandle* handle = Solver_handle_val(r);
  handle->solver = solver.release();
  handle->tm = acquire_tm(tm);
  CAMLreturn(r);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_new_term_manager(){
  CAMLparam0();
  CAMLlocal1(vt);
  CVC5_TRY_CATCH_BEGIN;
  std::unique_ptr<TermManagerHandle> handle(
    new TermManagerHandle { new cvc5::TermManager(), 1 });
  vt = caml_alloc_custom_mem(&term_manager_operations,
             sizeof(TermManagerHandle*), heavy_custom_mem);
  TermManager_handle_val(vt) = handle.release();
  CAMLreturn(vt);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_term_equal(value t1, value t2){
  return Val_bool(*Term_val(t1) == *Term_val(t2));
}

CAMLprim value ocaml_cvc5_stub_sort_equal(value s1, value s2){
  return Val_bool(*Sort_val(s1) == *Sort_val(s2));
}

CAMLprim value ocaml_cvc5_stub_result_equal(value r1, value r2){
  return Val_bool(*Result_val(r1) == *Result_val(r2));
}

CAMLprim value ocaml_cvc5_stub_term_id(value v){
  CVC5_TRY_CATCH_BEGIN;
  return Val_int(Term_val(v)->getId());
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_term_kind(value v){
  CVC5_TRY_CATCH_BEGIN;
  return Val_int(Term_val(v)->getKind());
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_term_sort(value v){
  CAMLparam1(v);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  custom = make_sort(Term_val(v)->getSort(), Term_val(v)->getManager());
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_term_get_children(value v){
  CAMLparam1(v);
  CAMLlocal2(result, custom);
  CVC5_TRY_CATCH_BEGIN;
  Term* t = Term_val(v);
  TermManagerHandle* handle = t->getManager();
  std::vector<cvc5::Term> children(t->begin(), t->end());
  size_t n = children.size();
  result = caml_alloc(n, 0);
  for (size_t i = 0; i < n; i += 1) {
    custom = make_term(children[i], handle);
    Store_field(result, i, custom);
  }
  CAMLreturn(result);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_term_is_const_array(value v){
  CAMLparam1(v);
  CVC5_TRY_CATCH_BEGIN;
  CAMLreturn(Val_bool(Term_val(v)->isConstArray()));
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_term_get_const_array_base(value v){
  CAMLparam1(v);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  Term* t = Term_val(v);
  TermManagerHandle* handle = t->getManager();
  cvc5::Term base = t->getConstArrayBase();
  custom = make_term(base, handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_true(value v){
  CAMLparam1(v);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  custom = make_term(handle->tm->mkTrue(), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_false(value v){
  CAMLparam1(v);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  custom = make_term(handle->tm->mkFalse(), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_bool(value v, value b){
  CAMLparam2(v, b);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  custom = make_term(handle->tm->mkBoolean(Bool_val(b)), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_int(value v, value i){
  CAMLparam2(v, i);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  custom = make_term(handle->tm->mkInteger(Int_val(i)), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_integer_s(value v, value s){
  CAMLparam2(v, s);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  custom = make_term(handle->tm->mkInteger(ocaml_string(s)), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_real_s(value v, value r){
  CAMLparam2(v, r);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  custom = make_term(handle->tm->mkReal(ocaml_string(r)), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value native_cvc5_stub_mk_real_i(value v, int64_t i){
  CAMLparam1(v);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  custom = make_term(handle->tm->mkReal(i), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_real_i(value v, value i){
  return native_cvc5_stub_mk_real_i(v, Int64_val(i));
}

CAMLprim value native_cvc5_stub_mk_real(value v, int64_t num, int64_t den){
  CAMLparam1(v);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  custom = make_term(handle->tm->mkReal(num, den), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_real(value v, value num, value den){
  return native_cvc5_stub_mk_real(v, Int64_val(num), Int64_val(den));
}

CAMLprim value native_cvc5_stub_mk_bv(value v, intnat size, int64_t i){
  CAMLparam1(v);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  custom = make_term(handle->tm->mkBitVector(checked_bv_size(size), i), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_bv(value v, value size, value i){
  return native_cvc5_stub_mk_bv(v, Long_val(size), Int64_val(i));
}

CAMLprim value native_cvc5_stub_mk_bv_s(value v, intnat size, value s, intnat base){
  CAMLparam2(v, s);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  custom = make_term(handle->tm->mkBitVector(checked_bv_size(size), ocaml_string(s),
                                 checked_uint32(base, "invalid bit-vector base")),
         handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_bv_s(value v, value size, value s, value base){
  return native_cvc5_stub_mk_bv_s(v, Long_val(size), s, Long_val(base));
}

CAMLprim value ocaml_cvc5_stub_term_to_string(value v){
  CAMLparam1(v);
  CVC5_TRY_CATCH_BEGIN;
  CAMLreturn(caml_copy_string(Term_val(v)->toString().c_str()));
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_string(value v, value s, value b){
  CAMLparam3(v, s, b);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  std::string raw = ocaml_string(s);
  cvc5::Term term = Bool_val(b)
    ? handle->tm->mkString(utf8_to_escaped_ascii(raw), true)
    : handle->tm->mkString(utf8_to_u32(raw));
  custom = make_term(term, handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_term(value v, value kind, value t){
  CAMLparam3(v, kind, t);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  std::vector<cvc5::Term> args;
  size_t arity = Wosize_val(t);
  args.reserve(arity);

  for (size_t i = 0; i < arity; i++)
    args.emplace_back(*Term_val(Field(t, i)));

  custom = make_term(handle->tm->mkTerm((cvc5::Kind)Int_val(kind), args), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_term_1(value v, value kind, value t){
  CAMLparam3(v, kind, t);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  std::vector<cvc5::Term> args = {*Term_val(t)};
  custom = make_term(handle->tm->mkTerm((cvc5::Kind)Int_val(kind), args), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_term_2(value v, value kind, value t1, value t2){
  CAMLparam4(v, kind, t1, t2);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  std::vector<cvc5::Term> args = {*Term_val(t1), *Term_val(t2)};
  custom = make_term(handle->tm->mkTerm((cvc5::Kind)Int_val(kind), args), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_term_3(value v, value kind, value t1, value t2, value t3){
  CAMLparam5(v, kind, t1, t2, t3);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  std::vector<cvc5::Term> args = {*Term_val(t1), *Term_val(t2), *Term_val(t3)};
  custom = make_term(handle->tm->mkTerm((cvc5::Kind)Int_val(kind), args), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_term_with_op(value v, value op, value t){
  CAMLparam3(v, op, t);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  std::vector<cvc5::Term> args;
  size_t arity = Wosize_val(t);
  args.reserve(arity);

  for (size_t i = 0; i < arity; i++)
    args.emplace_back(*Term_val(Field(t, i)));

  custom = make_term(handle->tm->mkTerm(*OP_val(op), args), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_declare_fun(value slv, value symbol, value sorts, value r) {
  CAMLparam4(slv, symbol, sorts, r);
  CAMLlocal1(custom);
  cvc5::Solver* solver = Solver_val(slv);
  CVC5_TRY_CATCH_BEGIN;
  std::vector<cvc5::Sort> sort_vec;
  size_t arity = Wosize_val(sorts);
  sort_vec.reserve(arity);

  for (size_t i = 0; i < arity; i++)
    sort_vec.emplace_back(*Sort_val(Field(sorts, i)));

  custom = make_term(solver->declareFun(ocaml_string(symbol), sort_vec, *Sort_val(r)),
         Solver_tm_val(slv));
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_var_s(value v, value s, value n){
  CAMLparam3(v, s, n);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  cvc5::Sort sort = *Sort_val(s);
  TermManagerHandle* handle = tm_handle(v);
  custom = make_term(handle->tm->mkVar(sort, ocaml_string(n)), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_var(value v, value s){
  CAMLparam2(v, s);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  cvc5::Sort sort = *Sort_val(s);
  TermManagerHandle* handle = tm_handle(v);
  custom = make_term(handle->tm->mkVar(sort), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value
ocaml_cvc5_stub_define_fun(value slv, value symbol, value vars, value s, value body){
  CAMLparam5(slv, symbol, vars, s, body);
  CAMLlocal1(custom);
  cvc5::Solver* solver = Solver_val(slv);
  CVC5_TRY_CATCH_BEGIN;
  std::vector<cvc5::Term> var_vec;
  size_t arity = Wosize_val(vars);
  var_vec.reserve(arity);

  for (size_t i = 0; i < arity; i++)
    var_vec.emplace_back(*Term_val(Field(vars, i)));

  custom = make_term(solver->defineFun(ocaml_string(symbol), var_vec, *Sort_val(s),
                           *Term_val(body)),
         Solver_tm_val(slv));
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_get_int_value(value t){
  CAMLparam1(t);
  CVC5_TRY_CATCH_BEGIN;
  std::string text = Term_val(t)->getIntegerValue();
  CAMLreturn(caml_copy_string(text.c_str()));
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_is_int_value(value t){
  CVC5_TRY_CATCH_BEGIN;
  return Val_bool(Term_val(t)->isIntegerValue());
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_get_real_value(value t){
  CAMLparam1(t);
  CVC5_TRY_CATCH_BEGIN;
  std::string text = Term_val(t)->getRealValue();
  CAMLreturn(caml_copy_string(text.c_str()));
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_is_real_value(value t){
  return Val_bool(Term_val(t)->isRealValue());
}

CAMLprim value ocaml_cvc5_stub_is_string_value(value t){
  return Val_bool(Term_val(t)->isStringValue());
}

CAMLprim value ocaml_cvc5_stub_get_string_value(value t){
  CAMLparam1(t);
  CAMLlocal1(res);
  CVC5_TRY_CATCH_BEGIN;
  std::u32string ws = Term_val(t)->getU32StringValue();
  std::string text;
  text.reserve(ws.size());
  for (char32_t cp : ws) append_utf8(text, static_cast<uint32_t>(cp));
  res = caml_alloc_initialized_string(text.size(), text.data());
  CAMLreturn(res);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_get_int32_value(value t){
  CVC5_TRY_CATCH_BEGIN;
  return caml_copy_int32(Term_val(t)->getInt32Value());
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_is_int32_value(value t){
  return Val_bool(Term_val(t)->isInt32Value());
}

CAMLprim value ocaml_cvc5_stub_get_int64_value(value t){
  CVC5_TRY_CATCH_BEGIN;
  return caml_copy_int64(Term_val(t)->getInt64Value());
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_is_int64_value(value t){
  return Val_bool(Term_val(t)->isInt64Value());
}

CAMLprim value ocaml_cvc5_stub_get_uint32_value(value t){
  CVC5_TRY_CATCH_BEGIN;
  return Val_int(Term_val(t)->getUInt32Value());
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_is_uint32_value(value t){
  return Val_bool(Term_val(t)->isUInt32Value());
}

CAMLprim value ocaml_cvc5_stub_get_uint64_value(value t){
  CAMLparam1(t);
  CVC5_TRY_CATCH_BEGIN;
  CAMLreturn(caml_copy_int64(Term_val(t)->getUInt64Value()));
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_is_uint64_value(value t){
  return Val_bool(Term_val(t)->isUInt64Value());
}

CAMLprim value native_cvc5_stub_get_bv_value(value t, intnat base){
  CAMLparam1(t);
  CVC5_TRY_CATCH_BEGIN;
  std::string text = Term_val(t)->getBitVectorValue(
    checked_uint32(base, "invalid bit-vector base"));
  CAMLreturn(caml_copy_string(text.c_str()));
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_get_bv_value(value t, value base){
  return native_cvc5_stub_get_bv_value(t, Long_val(base));
}

CAMLprim value ocaml_cvc5_stub_is_bv_value(value t){
  return Val_bool(Term_val(t)->isBitVectorValue());
}

CAMLprim value ocaml_cvc5_stub_get_rm_value(value t){
  CVC5_TRY_CATCH_BEGIN;
  return Val_int((int)(Term_val(t)->getRoundingModeValue()));
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_is_rm_value(value t){
  CVC5_TRY_CATCH_BEGIN;
  return Val_bool(Term_val(t)->isRoundingModeValue());
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_is_fp_value(value t) {
  CAMLparam1(t);
  CVC5_TRY_CATCH_BEGIN;
  CAMLreturn(Val_bool(Term_val(t)->isFloatingPointValue()));
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_get_fp_value(value t) {
  CAMLparam1(t);
  CAMLlocal2(custom, term);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = Term_val(t)->getManager();
  const auto fp = Term_val(t)->getFloatingPointValue();
  int ebits = std::get<0>(fp);
  int sbits = std::get<1>(fp);
  term = make_term(std::get<2>(fp), handle);
  custom = caml_alloc_tuple(3);
  Store_field (custom, 0, Val_int(ebits));
  Store_field (custom, 1, Val_int(sbits));
  Store_field (custom, 2, term);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_is_bool_value(value t){
  CAMLparam1(t);
  CVC5_TRY_CATCH_BEGIN;
  CAMLreturn(Val_bool(Term_val(t)->isBooleanValue()));
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_get_bool_value(value t){
  CVC5_TRY_CATCH_BEGIN;
  return Val_bool(Term_val(t)->getBooleanValue());
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_rounding_mode(value v, value rm){
  CAMLparam2(v, rm);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  custom = make_term(handle->tm->mkRoundingMode((cvc5::RoundingMode)Int_val(rm)), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_get_boolean_sort(value v){
  CAMLparam1(v);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  custom = make_sort(handle->tm->getBooleanSort(), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_get_integer_sort(value v){
  CAMLparam1(v);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  custom = make_sort(handle->tm->getIntegerSort(), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value native_cvc5_stub_mk_bitvector_sort(value v, intnat size){
  CAMLparam1(v);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  custom = make_sort(handle->tm->mkBitVectorSort(checked_bv_size(size)), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_bitvector_sort(value v, value size){
  return native_cvc5_stub_mk_bitvector_sort(v, Long_val(size));
}

CAMLprim value ocaml_cvc5_stub_get_real_sort(value v){
  CAMLparam1(v);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  custom = make_sort(handle->tm->getRealSort(), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_get_string_sort(value v){
  CAMLparam1(v);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  custom = make_sort(handle->tm->getStringSort(), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_get_regexp_sort(value v){
  CAMLparam1(v);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  custom = make_sort(handle->tm->getRegExpSort(), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_get_rm_sort(value v){
  CAMLparam1(v);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  custom = make_sort(handle->tm->getRoundingModeSort(), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_sort_get_bv_size(value v){
  CVC5_TRY_CATCH_BEGIN;
  return Val_int(Sort_val(v)->getBitVectorSize());
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_sort_is_array(value v){
  CAMLparam1(v);
  CVC5_TRY_CATCH_BEGIN;
  CAMLreturn(Val_bool(Sort_val(v)->isArray()));
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_sort_get_array_index_sort(value v){
  CAMLparam1(v);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  custom = make_sort(Sort_val(v)->getArrayIndexSort(), Sort_val(v)->getManager());
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_sort_get_array_element_sort(value v){
  CAMLparam1(v);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  custom = make_sort(Sort_val(v)->getArrayElementSort(), Sort_val(v)->getManager());
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value native_cvc5_stub_mk_fp_sort(value v, intnat exp, intnat sig){
  CAMLparam1(v);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  custom = make_sort(handle->tm->mkFloatingPointSort(
      checked_uint32(exp, "invalid floating-point exponent width"),
      checked_uint32(sig, "invalid floating-point significand width")), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_fp_sort(value v, value exp, value sig){
  return native_cvc5_stub_mk_fp_sort(v, Long_val(exp), Long_val(sig));
}

CAMLprim value ocaml_cvc5_stub_mk_seq_sort(value v, value sort){
  CAMLparam2(v, sort);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  custom = make_sort(handle->tm->mkSequenceSort(*Sort_val(sort)), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_array_sort(value v, value index, value elem){
  CAMLparam3(v, index, elem);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  custom = make_sort(handle->tm->mkArraySort(*Sort_val(index), *Sort_val(elem)), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_function_sort(value v, value sorts, value r){
  CAMLparam3(v, sorts, r);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  std::vector<cvc5::Sort> sort_vec;
  size_t arity = Wosize_val(sorts);
  sort_vec.reserve(arity);
  for (size_t i = 0; i < arity; i++)
    sort_vec.emplace_back(*Sort_val(Field(sorts, i)));
  custom = make_sort(handle->tm->mkFunctionSort(sort_vec, *Sort_val(r)), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_uninterpreted_sort(value v, value s){
  CAMLparam2(v, s);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  custom = make_sort(handle->tm->mkUninterpretedSort(ocaml_string(s)), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_sort_to_string(value v){
  CAMLparam1(v);
  CVC5_TRY_CATCH_BEGIN;
  CAMLreturn(caml_copy_string(Sort_val(v)->toString().c_str()));
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_const_s(value v, value sort, value n) {
  CAMLparam3(v, sort, n);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  /* cvc5 >= 1.4 returns a fresh term from mkConst even for the same symbol,
     so the bindings keep a cache keyed on the name and the sort. */
  std::pair<std::string, cvc5::Sort> key(ocaml_string(n), *Sort_val(sort));
  auto it = handle->const_map.find(key);
  if (it == handle->const_map.end()) {
    cvc5::Term t = handle->tm->mkConst(key.second, key.first);
    it = handle->const_map.emplace(std::move(key), t).first;
  }
  custom = make_term(it->second, handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_const(value v, value sort){
  CAMLparam2(v, sort);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  cvc5::Sort s = *Sort_val(sort);
  TermManagerHandle* handle = tm_handle(v);
  custom = make_term(handle->tm->mkConst(s), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_assert_formula(value v, value t){
  CVC5_TRY_CATCH_BEGIN;
  Solver_val(v)->assertFormula(*Term_val(t));
  return Val_unit;
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_check_sat(value v){
  CAMLparam1(v);
  CAMLlocal1(custom);
  cvc5::Solver* solver = Solver_val(v);
  CVC5_TRY_CATCH_BEGIN;
  custom = make_result(solver->checkSat());
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_check_sat_assuming(value v, value t){
  CAMLparam2(v, t);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  std::vector<cvc5::Term> assumptions;
  size_t arity = Wosize_val(t);
  assumptions.reserve(arity);

  for (size_t i = 0; i < arity; i++)
    assumptions.emplace_back(*Term_val(Field(t, i)));

  custom = make_result(Solver_val(v)->checkSatAssuming(assumptions));
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_result_is_sat(value v){
  CVC5_TRY_CATCH_BEGIN;
  return Val_bool(Result_val(v)->isSat());
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_result_is_unsat(value v){
  CVC5_TRY_CATCH_BEGIN;
  return Val_bool(Result_val(v)->isUnsat());
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_result_is_unknown(value v){
  CVC5_TRY_CATCH_BEGIN;
  return Val_bool(Result_val(v)->isUnknown());
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_result_to_string(value v){
  CAMLparam1(v);
  CVC5_TRY_CATCH_BEGIN;
  CAMLreturn(caml_copy_string(Result_val(v)->toString().c_str()));
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_set_logic(value v, value s){
  CVC5_TRY_CATCH_BEGIN;
  Solver_val(v)->setLogic(ocaml_string(s));
  return Val_unit;
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_set_option(value s, value opt, value v){
  CVC5_TRY_CATCH_BEGIN;
  Solver_val(s)->setOption(ocaml_string(opt), ocaml_string(v));
  return Val_unit;
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_simplify(value v, value t){
  CAMLparam2(v, t);
  CAMLlocal1(custom);
  TermManagerHandle* handle = Solver_tm_val(v);
  CVC5_TRY_CATCH_BEGIN;
  custom = make_term(Solver_val(v)->simplify(*Term_val(t)), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_push(value v, value t){
  CVC5_TRY_CATCH_BEGIN;
  Solver_val(v)->push(Int_val(t));
  return Val_unit;
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_pop(value v, value t){
  CVC5_TRY_CATCH_BEGIN;
  Solver_val(v)->pop(Int_val(t));
  return Val_unit;
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_reset_assertions(value v){
  CVC5_TRY_CATCH_BEGIN;
  Solver_val(v)->resetAssertions();
  return Val_unit;
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_solver_get_value(value v, value t){
  CAMLparam2(v, t);
  CAMLlocal1(custom);
  TermManagerHandle* handle = Solver_tm_val(v);
  CVC5_TRY_CATCH_BEGIN;
  custom = make_term(Solver_val(v)->getValue(*Term_val(t)), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_solver_get_values(value v, value ts){
  CAMLparam2(v, ts);
  CAMLlocal2(result, custom);
  TermManagerHandle* handle = Solver_tm_val(v);
  CVC5_TRY_CATCH_BEGIN;
  std::vector<cvc5::Term> terms;
  size_t arity = Wosize_val(ts);
  terms.reserve(arity);

  for (size_t i = 0; i < arity; i++)
    terms.emplace_back(*Term_val(Field(ts, i)));

  std::vector<cvc5::Term> values = Solver_val(v)->getValue(terms);
  size_t n = values.size();
  result = caml_alloc(n, 0);
  for (size_t i = 0; i < n; i += 1) {
    custom = make_term(values[i], handle);
    Store_field(result, i, custom);
  }
  CAMLreturn(result);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_get_model_domain_elements(value v, value s){
  CAMLparam2(v, s);
  CAMLlocal2(result, custom);
  TermManagerHandle* handle = Solver_tm_val(v);
  CVC5_TRY_CATCH_BEGIN;
  std::vector<cvc5::Term> elements = Solver_val(v)->getModelDomainElements(*Sort_val(s));
  size_t n = elements.size();
  result = caml_alloc(n, 0);
  for (size_t i = 0; i < n; i += 1) {
    custom = make_term(elements[i], handle);
    Store_field(result, i, custom);
  }
  CAMLreturn(result);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_get_unsat_core(value v){
  CAMLparam1(v);
  CAMLlocal2(result, custom);
  TermManagerHandle* handle = Solver_tm_val(v);
  CVC5_TRY_CATCH_BEGIN;
  std::vector<cvc5::Term> core = Solver_val(v)->getUnsatCore();
  size_t n = core.size();
  result = caml_alloc(n, 0);
  for (size_t i = 0; i < n; i += 1) {
    custom = make_term(core[i], handle);
    Store_field(result, i, custom);
  }
  CAMLreturn(result);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_fp_from_terms(value v, value sign, value exp, value sig){
  CAMLparam4(v, sign, exp, sig);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  custom = make_term(handle->tm->mkFloatingPoint(*Term_val(sign), *Term_val(exp), *Term_val(sig)), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value native_cvc5_stub_mk_fp(value v, intnat exp, intnat sig, value val){
  CAMLparam2(v, val);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  custom = make_term(handle->tm->mkFloatingPoint(
           checked_uint32(exp, "invalid floating-point exponent width"),
           checked_uint32(sig, "invalid floating-point significand width"),
           *Term_val(val)),
         handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_fp(value v, value sign, value exp, value sig){
  return native_cvc5_stub_mk_fp(v, Long_val(sign), Long_val(exp), sig);
}

CAMLprim value native_cvc5_stub_mk_fp_pos_inf(value v, intnat sign, intnat exp){
  CAMLparam1(v);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  custom = make_term(handle->tm->mkFloatingPointPosInf(
           checked_uint32(sign, "invalid floating-point exponent width"),
           checked_uint32(exp, "invalid floating-point significand width")),
         handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_fp_pos_inf(value v, value sign, value exp){
  return native_cvc5_stub_mk_fp_pos_inf(v, Long_val(sign), Long_val(exp));
}

CAMLprim value native_cvc5_stub_mk_fp_neg_inf(value v, intnat sign, intnat exp){
  CAMLparam1(v);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  custom = make_term(handle->tm->mkFloatingPointNegInf(
           checked_uint32(sign, "invalid floating-point exponent width"),
           checked_uint32(exp, "invalid floating-point significand width")),
         handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_fp_neg_inf(value v, value sign, value exp){
  return native_cvc5_stub_mk_fp_neg_inf(v, Long_val(sign), Long_val(exp));
}

CAMLprim value native_cvc5_stub_mk_fp_nan(value v, intnat sign, intnat exp){
  CAMLparam1(v);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  custom = make_term(handle->tm->mkFloatingPointNaN(
           checked_uint32(sign, "invalid floating-point exponent width"),
           checked_uint32(exp, "invalid floating-point significand width")),
         handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_fp_nan(value v, value sign, value exp){
  return native_cvc5_stub_mk_fp_nan(v, Long_val(sign), Long_val(exp));
}

CAMLprim value native_cvc5_stub_mk_fp_pos_zero(value v, intnat sign, intnat exp){
  CAMLparam1(v);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  custom = make_term(handle->tm->mkFloatingPointPosZero(
           checked_uint32(sign, "invalid floating-point exponent width"),
           checked_uint32(exp, "invalid floating-point significand width")),
         handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_fp_pos_zero(value v, value sign, value exp){
  return native_cvc5_stub_mk_fp_pos_zero(v, Long_val(sign), Long_val(exp));
}

CAMLprim value native_cvc5_stub_mk_fp_neg_zero(value v, intnat sign, intnat exp){
  CAMLparam1(v);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  custom = make_term(handle->tm->mkFloatingPointNegZero(
           checked_uint32(sign, "invalid floating-point exponent width"),
           checked_uint32(exp, "invalid floating-point significand width")),
         handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_fp_neg_zero(value v, value sign, value exp){
  return native_cvc5_stub_mk_fp_neg_zero(v, Long_val(sign), Long_val(exp));
}

CAMLprim value ocaml_cvc5_stub_get_model(value v, value sorts, value vars){
  CAMLparam3(v, sorts, vars);
  size_t n_sorts = Wosize_val(sorts);
  size_t n_vars = Wosize_val(vars);
  CVC5_TRY_CATCH_BEGIN;
  std::vector<cvc5::Sort> sort_vec;
  std::vector<cvc5::Term> term_vec;
  sort_vec.reserve(n_sorts);
  term_vec.reserve(n_vars);

  for (size_t i = 0; i < n_sorts; i++)
    sort_vec.emplace_back(*Sort_val(Field(sorts, i)));

  for (size_t i = 0; i < n_vars; i++)
    term_vec.emplace_back(*Term_val(Field(vars, i)));

  std::string model = Solver_val(v)->getModel(sort_vec, term_vec);
  CAMLreturn(caml_copy_string(model.c_str()));
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_mk_op(value v, value kind, value args){
  CAMLparam3(v, kind, args);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  TermManagerHandle* handle = tm_handle(v);
  std::vector<uint32_t> term_vec;
  size_t arity = Wosize_val(args);
  term_vec.reserve(arity);

  for (size_t i = 0; i < arity; i++)
    term_vec.emplace_back(Int_val(Field(args, i)));

  custom = make_op(handle->tm->mkOp((cvc5::Kind)Int_val(kind), term_vec), handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_op_equal(value o1, value o2){
  return Val_bool(*OP_val(o1) == *OP_val(o2));
}

CAMLprim value ocaml_cvc5_stub_op_to_string(value v){
  CAMLparam1(v);
  CVC5_TRY_CATCH_BEGIN
  CAMLreturn(caml_copy_string(OP_val(v)->toString().c_str()));
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_op_get_kind(value v){
  return Val_int(OP_val(v)->getKind());
}

CAMLprim value ocaml_cvc5_stub_op_get_num_indices(value v){
  return Val_int(OP_val(v)->getNumIndices());
}

CAMLprim value ocaml_cvc5_stub_op_get_index(value v, value i){
  CAMLparam2(v, i);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  cvc5::Op op = *OP_val(v);
  size_t index = Int_val(i);
  custom = make_term(op[index], OP_val(v)->getManager());
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_op_is_indexed(value v){
  return Val_bool(OP_val(v)->isIndexed());
}

CAMLprim intnat native_cvc5_stub_op_hash(value v){
  return std::hash<cvc5::Op>{}(*OP_val(v));
}

CAMLprim value ocaml_cvc5_stub_op_hash(value v){
  return Val_long(native_cvc5_stub_op_hash(v));
}

CAMLprim value ocaml_cvc5_stub_solver_mk_grammar(value s, value t1, value t2){
  CAMLparam3(s, t1, t2);
  CAMLlocal1(custom);
  cvc5::Solver* solver = Solver_val(s);
  CVC5_TRY_CATCH_BEGIN;

  std::vector<cvc5::Term> nonterminal_vec;
  size_t arity1 = Wosize_val(t1);
  nonterminal_vec.reserve(arity1);
  for (size_t i = 0; i < arity1; i++) {
    nonterminal_vec.emplace_back(*Term_val(Field(t1, i)));
  }

  std::vector<cvc5::Term> rules_vec;
  size_t arity2 = Wosize_val(t2);
  rules_vec.reserve(arity2);
  for (size_t i = 0; i < arity2; i++) {
    rules_vec.emplace_back(*Term_val(Field(t2, i)));
  }

  custom = make_grammar(solver->mkGrammar(nonterminal_vec, rules_vec), Solver_tm_val(s));
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_solver_synth_fun_grammar(value s, value tm, value name, value terms, value sort, value gram) {
  CAMLparam5(s, name, terms, sort, gram);
  CAMLxparam1(tm);
  CAMLlocal1(custom);
  TermManagerHandle* handle = Solver_tm_val(s);
  CVC5_TRY_CATCH_BEGIN;

  std::vector<cvc5::Term> inputs;
  size_t arity = Wosize_val(terms);
  inputs.reserve(arity);

  for (size_t i = 0; i < arity; i++) {
    inputs.emplace_back(*Term_val(Field(terms, i)));
  }

  cvc5::Term fun = Solver_val(s)->synthFun(ocaml_string(name), inputs,
                                           *(Sort_val(sort)),
                                           *(Grammar_val(gram)));

  custom = make_term(fun, handle);

  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_synth_fun_unpack(value* argv, int argc) {
  return ocaml_cvc5_stub_solver_synth_fun_grammar(argv[0], argv[1], argv[2], argv[3], argv[4], argv[5]);
}

CAMLprim value ocaml_cvc5_stub_solver_synth_fun(value s, value tm, value name, value terms, value sort) {
  CAMLparam5(s, tm, name, terms, sort);
  CAMLlocal1(custom);
  TermManagerHandle* handle = Solver_tm_val(s);
  CVC5_TRY_CATCH_BEGIN;

  std::vector<cvc5::Term> inputs;
  size_t arity = Wosize_val(terms);
  inputs.reserve(arity);

  for (size_t i = 0; i < arity; i++) {
    inputs.emplace_back(*Term_val(Field(terms, i)));
  }

  cvc5::Term fun = Solver_val(s)->synthFun(ocaml_string(name), inputs,
                                           *(Sort_val(sort)));

  custom = make_term(fun, handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_solver_declare_sygus_var(value s, value name, value sort) {
  CAMLparam3(s, name, sort);
  CAMLlocal1(custom);
  TermManagerHandle* handle = Solver_tm_val(s);
  CVC5_TRY_CATCH_BEGIN;

  cvc5::Term var = Solver_val(s)->declareSygusVar(ocaml_string(name),
                                                  *(Sort_val(sort)));

  custom = make_term(var, handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_solver_add_sygus_constraint(value s, value term) {
  CAMLparam2(s, term);
  CVC5_TRY_CATCH_BEGIN;
  Solver_val(s)->addSygusConstraint(*(Term_val(term)));
  CAMLreturn(Val_unit);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_solver_add_sygus_assume(value s, value term) {
  CAMLparam2(s, term);
  CVC5_TRY_CATCH_BEGIN;
  Solver_val(s)->addSygusAssume(*(Term_val(term)));
  CAMLreturn(Val_unit);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_solver_check_synth(value s) {
  CAMLparam1(s);
  CAMLlocal1(custom);
  CVC5_TRY_CATCH_BEGIN;
  custom = make_synth_result(Solver_val(s)->checkSynth());
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_grammar_add_rules(value gram, value term, value terms) {
  CAMLparam3(gram, term, terms);
  Grammar* grammar = Grammar_val(gram);
  CVC5_TRY_CATCH_BEGIN;

  std::vector<cvc5::Term> rules;
  size_t arity = Wosize_val(terms);
  rules.reserve(arity);

  for (size_t i = 0; i < arity; i++) {
    rules.emplace_back(*Term_val(Field(terms, i)));
  }

  grammar->addRules(*Term_val(term), rules);
  CAMLreturn(Val_unit);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_solver_get_synth_solution(value s, value term) {
  CAMLparam2(s, term);
  CAMLlocal1(custom);
  TermManagerHandle* handle = Solver_tm_val(s);
  CVC5_TRY_CATCH_BEGIN;
  cvc5::Term sol = Solver_val(s)->getSynthSolution(*(Term_val(term)));
  custom = make_term(sol, handle);
  CAMLreturn(custom);
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_synthresult_is_null(value res) {
  CAMLparam1(res);
  CVC5_TRY_CATCH_BEGIN;
  CAMLreturn(Val_bool(Synthresult_val(res)->isNull()));
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_synthresult_has_solution(value res) {
  CAMLparam1(res);
  CVC5_TRY_CATCH_BEGIN;
  CAMLreturn(Val_bool(Synthresult_val(res)->hasSolution()));
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_synthresult_no_solution(value res) {
  CAMLparam1(res);
  CVC5_TRY_CATCH_BEGIN;
  CAMLreturn(Val_bool(Synthresult_val(res)->hasNoSolution()));
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_synthresult_is_unknown(value res) {
  CAMLparam1(res);
  CVC5_TRY_CATCH_BEGIN;
  CAMLreturn(Val_bool(Synthresult_val(res)->isUnknown()));
  CVC5_TRY_CATCH_END;
}

CAMLprim value ocaml_cvc5_stub_synthresult_to_string(value res) {
  CAMLparam1(res);
  CVC5_TRY_CATCH_BEGIN;
  CAMLreturn(caml_copy_string(Synthresult_val(res)->toString().data()));
  CVC5_TRY_CATCH_END;
}

} // extern "C"
