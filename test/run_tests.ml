(* SPDX-License-Identifier: MIT *)
(* Copyright (C) 2024-2025 formalsec *)
(* Written by Joao Pereira *)

open Cvc5
open Alcotest

let is_true msg result = check bool msg true result

(* A formula with logical value true should produce SAT *)
let test_trivial () =
  let tm = TermManager.mk_tm () in
  let solver = Solver.mk_solver tm in
  let true_const = Term.mk_true tm in
  Solver.assert_formula solver true_const;
  let result = Solver.check_sat solver in
  is_true "is sat" (Result.is_sat result)

(* Test term simplification *)
let test_terms_simplification () =
  let tm = TermManager.mk_tm () in
  let solver = Solver.mk_solver tm in
  let int_sort = Sort.mk_int_sort tm in
  let zero = Term.mk_int tm 0 in
  let x = Term.mk_const_s tm int_sort "x" in
  let x_geq_zero = Term.mk_term tm Kind.Geq [| x; zero |] in
  let x_geq_zero_not = Term.mk_term tm Kind.Not [| x_geq_zero |] in
  let x_geq_zero_not_not = Term.mk_term tm Kind.Not [| x_geq_zero_not |] in
  (* x >= 0 and ~(~(x >= 0) should be considered equal terms after simplications *)
  let simplified = Solver.simplify solver x_geq_zero_not_not in
  is_true "term equal after simplification" (Term.equal x_geq_zero simplified)

(* Different terms should not be considered equal *)
let test_terms_not_equal () =
  let tm = TermManager.mk_tm () in
  let int_sort = Sort.mk_int_sort tm in
  let zero = Term.mk_int tm 0 in
  let x = Term.mk_const_s tm int_sort "x" in
  let x_geq_zero = Term.mk_term tm Kind.Geq [| x; zero |] in
  let false_const = Term.mk_false tm in
  is_true "different terms not equal" (not (Term.equal false_const x_geq_zero))

(* Term.kind returns the correct Kind of a term *)
let test_terms_kind () =
  let tm = TermManager.mk_tm () in
  let int_sort = Sort.mk_int_sort tm in
  let zero = Term.mk_int tm 0 in
  let x = Term.mk_const_s tm int_sort "x" in
  let x_geq_zero = Term.mk_term tm Kind.Geq [| x; zero |] in
  is_true "term kind is geq" (Term.kind x_geq_zero = Kind.Geq);
  is_true "term kind is not not" (not (Term.kind x_geq_zero = Kind.Not))

(* Test checking the satisfiability with assumptions *)
let test_terms_check_sat_assuming () =
  let tm = TermManager.mk_tm () in
  let solver = Solver.mk_solver tm in
  let int_sort = Sort.mk_int_sort tm in
  let zero = Term.mk_int tm 0 in
  let x = Term.mk_const_s tm int_sort "x" in
  let x_geq_zero = Term.mk_term tm Kind.Geq [| x; zero |] in
  let x_lt_one = Term.mk_term tm Kind.Lt [| x; Term.mk_int tm 1 |] in
  Solver.assert_formula solver x_geq_zero;
  let result = Solver.check_sat_assuming solver [| x_lt_one |] in
  is_true "check sat assuming is sat" (Result.is_sat result)

(* Check int values construction and interpretation *)
let test_val_interp_int () =
  let tm = TermManager.mk_tm () in
  let one = Term.mk_int tm 1 in
  is_true "is int" (Term.is_int one);
  check int "get int" 1 (Term.get_int one)

(* Check real values contruction and interpretation *)
let test_val_interp_real () =
  let one_float_s = Term.mk_real_s (TermManager.mk_tm ()) "1.0" in
  is_true "is real (s)" (Term.is_real one_float_s);
  check (float 0.0001) "get real (s)" 1.0 (Term.get_real one_float_s);

  let one_float_nd = Term.mk_real (TermManager.mk_tm ()) 1L 2L in
  is_true "is real (nd)" (Term.is_real one_float_nd);
  check (float 0.0001) "get real (nd)" 0.5 (Term.get_real one_float_nd);

  let one_float_i = Term.mk_real_i (TermManager.mk_tm ()) 1L in
  is_true "is real (i)" (Term.is_real one_float_i);
  check (float 0.0001) "get real (i)" 1.0 (Term.get_real one_float_i)

(* Check boolean values construction and interpretation *)
let test_val_interp_bool () =
  let tm = TermManager.mk_tm () in
  let true1 = Term.mk_bool tm true in
  is_true "is bool" (Term.is_bool true1);
  is_true "get bool" (Term.get_bool true1);

  let true2 = Term.mk_true tm in
  is_true "is bool true" (Term.is_bool true2);
  is_true "get bool true" (Term.get_bool true2)

(* Check string values construction and interpretation *)
let test_val_interp_string () =
  let tm = TermManager.mk_tm () in
  let str = Term.mk_string tm "abc" in
  is_true "is string" (Term.is_string str);
  check string "get string" "abc" (Term.get_string str)

let test_model () =
  let tm = TermManager.mk_tm () in
  let solver = Solver.mk_solver tm in
  Solver.set_option solver "produce-models" "true";
  let int_sort = Sort.mk_int_sort tm in
  let zero = Term.mk_int tm 0 in
  let one = Term.mk_int tm 1 in
  let x = Term.mk_const_s tm int_sort "x" in
  let y = Term.mk_const_s tm int_sort "y" in
  let x_eq_zero = Term.mk_term tm Kind.Equal [| x; zero |] in
  let y_gt_one = Term.mk_term tm Kind.Gt [| y; one |] in
  Solver.assert_formula solver x_eq_zero;
  Solver.assert_formula solver y_gt_one;
  ignore (Solver.check_sat solver);
  (* check if model matches expected solution *)
  let sol = [| (x, 0); (y, 2) |] in
  Array.iter
    (fun (t, v) ->
      let v' = Solver.get_value solver t in
      let i = Term.get_int v' in
      check int "model value" v i )
    sol

let test_function_sort () =
  let tm = TermManager.mk_tm () in
  let solver = Solver.mk_solver tm in
  let int_sort = Sort.mk_int_sort tm in
  let fun_sort = Sort.mk_function_sort tm [| int_sort |] int_sort in
  let f = Term.mk_const_s tm fun_sort "f" in
  let x = Term.mk_const_s tm int_sort "x" in
  let app = Term.mk_term tm Kind.Apply_uf [| f; x |] in
  let zero = Term.mk_int tm 0 in
  let constraint_t = Term.mk_term tm Kind.Gt [| app; zero |] in
  Solver.assert_formula solver constraint_t;
  let result = Solver.check_sat solver in
  is_true "function sort is sat" (Result.is_sat result)

(* Select the index just written by a store returns the stored value *)
let test_arrays () =
  let tm = TermManager.mk_tm () in
  let solver = Solver.mk_solver tm in
  let int_sort = Sort.mk_int_sort tm in
  let arr_sort = Sort.mk_array_sort tm int_sort int_sort in
  let zero = Term.mk_int tm 0 in
  let one = Term.mk_int tm 1 in
  let i = Term.mk_const_s tm int_sort "i" in
  let a = Term.mk_const_s tm arr_sort "a" in
  is_true "array sort" (Sort.equal (Term.sort a) arr_sort);
  let b = Term.mk_term tm Kind.Store [| a; i; one |] in
  let b_i = Term.mk_term tm Kind.Select [| b; i |] in
  Solver.assert_formula solver (Term.mk_term tm Kind.Equal [| b_i; zero |]);
  let result = Solver.check_sat solver in
  is_true "select after store is unsat" (Result.is_unsat result)

(* The model value of an array decomposes into its entries and default value *)
let test_array_model () =
  let tm = TermManager.mk_tm () in
  let solver = Solver.mk_solver tm in
  Solver.set_option solver "produce-models" "true";
  let int_sort = Sort.mk_int_sort tm in
  let arr_sort = Sort.mk_array_sort tm int_sort int_sort in
  is_true "is array sort" (Sort.is_array arr_sort);
  is_true "index sort" (Sort.equal (Sort.array_index_sort arr_sort) int_sort);
  is_true "element sort"
    (Sort.equal (Sort.array_element_sort arr_sort) int_sort);
  let a = Term.mk_const_s tm arr_sort "a" in
  let select i = Term.mk_term tm Kind.Select [| a; Term.mk_int tm i |] in
  let eq x y = Term.mk_term tm Kind.Equal [| x; y |] in
  Solver.assert_formula solver (eq (select 1) (Term.mk_int tm 10));
  Solver.assert_formula solver (eq (select 2) (Term.mk_int tm 20));
  is_true "is sat" (Result.is_sat (Solver.check_sat solver));
  let entries, default = Term.get_array (Solver.get_value solver a) in
  let lookup i =
    match List.find_opt (fun (idx, _) -> Term.get_int idx = i) entries with
    | Some (_, v) -> Term.get_int v
    | None -> Term.get_int default
  in
  check int "a[1]" 10 (lookup 1);
  check int "a[2]" 20 (lookup 2)

(* Reset the assertions of a solver and checking its satisfiability should produce SAT *)
let test_reset () =
  let tm = TermManager.mk_tm () in
  let solver = Solver.mk_solver tm in
  let false_const = Term.mk_false tm in
  Solver.assert_formula solver false_const;
  Solver.reset solver;
  let result = Solver.check_sat solver in
  is_true "reset solver is sat" (Result.is_sat result)

(* Force finalizers to run, so bugs in the custom-block destructors surface. *)
let force_gc () =
  Gc.full_major ();
  Gc.compact ();
  Gc.full_major ()

(* Check the bit-width of a bit-vector sort. *)
let test_bv_size () =
  let tm = TermManager.mk_tm () in
  let sort = Sort.mk_bv_sort tm 9 in
  check int "bit-vector width" 9 (Sort.bv_size sort)

(* Check uint64 values. *)
let test_get_uint64 () =
  let tm = TermManager.mk_tm () in
  let t = Term.mk_int tm 42 in
  is_true "is uint64" (Term.is_uint64 t);
  check int64 "uint64 value" 42L (Term.get_uint64 t)

(* Check floating-point decomposition. *)
let check_get_fp () =
  let tm = TermManager.mk_tm () in
  let bv = Term.mk_bv_s tm 32 "1" 10 in
  let fp = Term.mk_fp tm 8 24 bv in
  let ebits, sbits, value = Term.get_fp fp in
  check int "exponent width" 8 ebits;
  check int "significand width" 24 sbits;
  is_true "value is a bit-vector" (Term.is_bv value);
  check int "bit-vector width" 32 (Sort.bv_size (Term.sort value))

let test_get_fp () =
  check_get_fp ();
  force_gc ()

(* Check that get_values returns one value per input term. *)
let check_get_values () =
  let tm = TermManager.mk_tm () in
  let solver = Solver.mk_solver tm in
  Solver.set_option solver "produce-models" "true";
  let int_sort = Sort.mk_int_sort tm in
  let x = Term.mk_const_s tm int_sort "x" in
  let y = Term.mk_const_s tm int_sort "y" in
  let eq a b = Term.mk_term tm Kind.Equal [| a; b |] in
  Solver.assert_formula solver (eq x (Term.mk_int tm 7));
  Solver.assert_formula solver (eq y (Term.mk_int tm 9));
  is_true "sat" (Result.is_sat (Solver.check_sat solver));
  let values = Solver.get_values solver [| x; y |] in
  check int "x" 7 (Term.get_int values.(0));
  check int "y" 9 (Term.get_int values.(1))

let test_get_values () =
  check_get_values ();
  force_gc ()

(* Constants with the same name but different sorts must not collide. *)
let test_const_s_name_clash () =
  let tm = TermManager.mk_tm () in
  let int_sort = Sort.mk_int_sort tm in
  let bool_sort = Sort.mk_bool_sort tm in
  let xi = Term.mk_const_s tm int_sort "x" in
  let xb = Term.mk_const_s tm bool_sort "x" in
  is_true "int constant keeps its sort" (Sort.equal (Term.sort xi) int_sort);
  is_true "bool constant keeps its sort" (Sort.equal (Term.sort xb) bool_sort);
  is_true "distinct terms" (not (Term.equal xi xb))

(* get_model must not read out of bounds when the lists differ in length. *)
let test_get_model_lengths () =
  let tm = TermManager.mk_tm () in
  let solver = Solver.mk_solver tm in
  Solver.set_option solver "produce-models" "true";
  let uninterpreted = Sort.mk_uninterpreted_sort tm "U" in
  ignore (Solver.check_sat solver);
  ignore (Solver.get_model solver [||] [||]);
  ignore (Solver.get_model solver [| uninterpreted |] [||])

(* CVC5 errors must be reported as Cvc5.Error. *)
let test_error_exception () =
  let tm = TermManager.mk_tm () in
  let t = Term.mk_bool tm true in
  let raised =
    try
      ignore (Term.get_int t);
      false
    with Error _ -> true
  in
  is_true "Cvc5.Error is raised" raised

(* Exact rationals are available through the string API. *)
let test_real_s () =
  let tm = TermManager.mk_tm () in
  let t = Term.mk_real tm 1L 3L in
  check string "exact rational" "1/3" (Term.get_real_s t)

(* Arbitrary-precision integers are available through the string API. *)
let test_big_int () =
  let tm = TermManager.mk_tm () in
  let repr = "1234567890123456789012345678901234567890" in
  let t = Term.mk_int_s tm repr in
  is_true "is int" (Term.is_int t);
  check string "big integer round trip" repr (Term.get_int_s t)

(* Unicode strings should round-trip as UTF-8. *)
let test_unicode_string () =
  let tm = TermManager.mk_tm () in
  let s = "héllo ☃" in
  let t = Term.mk_string tm s in
  check string "unicode round trip" s (Term.get_string t)

(* Embedded NUL bytes must not truncate the string. *)
let test_embedded_nul () =
  let tm = TermManager.mk_tm () in
  let s = "a\000b" in
  let t = Term.mk_string tm s in
  check string "embedded NUL" s (Term.get_string t)

(* Build a formula whose TermManager and Solver are unreachable once the
   function returns, so that only the result keeps them alive. *)
let[@inline never] formula_without_tm i =
  let tm = TermManager.mk_tm () in
  let solver = Solver.mk_solver tm in
  let int_sort = Sort.mk_int_sort tm in
  let x = Term.mk_const_s tm int_sort "x" in
  let t = Term.mk_term tm Kind.Geq [| x; Term.mk_int tm i |] in
  Solver.assert_formula solver t;
  ignore (Solver.check_sat solver);
  t

(* Repeated construction and collection exercises the TermManager refcount:
   the GC may finalize the TermManager, the Solver and the terms in any
   order. *)
let test_gc_stress () =
  for i = 1 to 20 do
    let t = formula_without_tm i in
    force_gc ();
    check string "term outlives its TermManager"
      (Printf.sprintf "(>= x %d)" i)
      (Term.to_string t);
    force_gc ()
  done

let raises_error msg f =
  is_true msg (match f () with _ -> false | exception Error _ -> true)

(* Invalid arguments and failing cvc5 calls must not leave half-built custom
   blocks behind: their finalizers would run on garbage during the GC. *)
let test_failed_construction () =
  let tm = TermManager.mk_tm () in
  for _ = 1 to 100 do
    raises_error "bv width 0" (fun () -> Term.mk_bv tm 0 1L);
    raises_error "negative bv width" (fun () -> Term.mk_bv_s tm (-1) "1" 2);
    raises_error "bv base" (fun () -> Term.mk_bv_s tm 8 "1" (-1));
    raises_error "fp width" (fun () -> Term.mk_fp_pos_inf tm (-1) 24);
    raises_error "fp width cvc5" (fun () -> Term.mk_fp_pos_inf tm 0 24);
    raises_error "arity" (fun () -> Term.mk_term tm Kind.Not [||]);
    raises_error "bv sort" (fun () -> Sort.mk_bv_sort tm 0)
  done;
  let t = Term.mk_bv tm 8 255L in
  raises_error "get_bv base" (fun () -> Term.get_bv t ((1 lsl 32) + 2));
  force_gc ()

(* A term can outlive the scopes that created it. *)
let test_scoped_lifetime () =
  let t =
    TermManager.with_tm (fun tm ->
      Solver.with_solver tm (fun solver ->
        let t = Term.mk_true tm in
        Solver.assert_formula solver t;
        ignore (Solver.check_sat solver);
        t ) )
  in
  check string "term survives its scopes" "true" (Term.to_string t);
  force_gc ()

(* Terms can be used as hash-table keys. *)
let test_term_table () =
  let tm = TermManager.mk_tm () in
  let t = Term.mk_true tm in
  let table = Term.Table.create 4 in
  Term.Table.replace table t 1;
  check (option int) "table lookup" (Some 1) (Term.Table.find_opt table t);
  check (option int) "equal term lookup" (Some 1)
    (Term.Table.find_opt table (Term.mk_true tm))

(* Results can be viewed as a plain variant. *)
let test_result_view () =
  let tm = TermManager.mk_tm () in
  let solver = Solver.mk_solver tm in
  match Result.view (Solver.check_sat solver) with
  | Result.Sat -> ()
  | Result.Unsat | Result.Unknown -> Alcotest.fail "expected sat"

(* Sorts and ops keep their TermManager alive, like terms do. *)
let[@inline never] sorts_and_op_without_tm () =
  let tm = TermManager.mk_tm () in
  ( Sort.mk_int_sort tm
  , Sort.mk_bv_sort tm 8
  , Op.mk_op tm Kind.Bitvector_extract [| 7; 4 |] )

let check_sort_op_outlive_tm () =
  let s, bv, op = sorts_and_op_without_tm () in
  force_gc ();
  check string "sort" "Int" (Sort.to_string s);
  check string "bv sort" "(_ BitVec 8)" (Sort.to_string bv);
  check string "op" "(_ extract 7 4)" (Op.to_string op)

let test_sort_op_outlive_tm () =
  check_sort_op_outlive_tm ();
  force_gc ()

(* Distinct sorts that print the same must remain distinct. *)
let test_const_s_same_sort_name () =
  let tm = TermManager.mk_tm () in
  let u1 = Sort.mk_uninterpreted_sort tm "U" in
  let u2 = Sort.mk_uninterpreted_sort tm "U" in
  let x1 = Term.mk_const_s tm u1 "x" in
  let x2 = Term.mk_const_s tm u2 "x" in
  is_true "x1 has sort u1" (Sort.equal (Term.sort x1) u1);
  is_true "x2 has sort u2" (Sort.equal (Term.sort x2) u2);
  is_true "distinct sorts yield distinct constants" (not (Term.equal x1 x2));
  is_true "fresh constant keeps the requested sort"
    (Sort.equal (Term.sort (Term.mk_const_s tm u1 "x")) u1)

(* Escape sequences and non-ASCII UTF-8 can be mixed. *)
let test_unicode_escapes () =
  let tm = TermManager.mk_tm () in
  let t = Term.mk_string tm ~useEscSequences:true "\xc3\xa9\\u{41}" in
  check string "decoded" "\xc3\xa9A" (Term.get_string t);
  let t = Term.mk_string tm ~useEscSequences:true "\\u{\xc3\xa9}" in
  check string "malformed escape kept literally" "\\u{\xc3\xa9}"
    (Term.get_string t)

(* Invalid or unsupported UTF-8 is rejected. *)
let test_invalid_utf8 () =
  let tm = TermManager.mk_tm () in
  List.iter
    (fun (msg, s) ->
      raises_error msg (fun () -> Term.mk_string tm s);
      raises_error (msg ^ " (escapes)") (fun () ->
        Term.mk_string tm ~useEscSequences:true s ) )
    [ ("invalid byte", "\xff")
    ; ("overlong NUL", "\xc0\x80")
    ; ("overlong 3-byte", "\xe0\x80\xaf")
    ; ("surrogate", "\xed\xa0\x80")
    ; ("beyond cvc5 range", "\xf3\xa0\x80\x81")
    ; ("truncated", "\xc3")
    ];
  let t = Term.mk_string tm "\xf0\xaf\xbf\xbf" in
  check string "largest supported code point" "\xf0\xaf\xbf\xbf"
    (Term.get_string t)

(* Extended API coverage, exercised through the same Alcotest harness. *)
let test_api_sorts () =
  let tm = TermManager.mk_tm () in
  let int_sort = Sort.mk_int_sort tm in
  let bool_sort = Sort.mk_bool_sort tm in
  is_true "is int sort" (Sort.is_int int_sort);
  is_true "is bool sort" (Sort.is_bool bool_sort);
  is_true "param sort has a representation"
    (String.length (Sort.to_string (Sort.mk_param_sort tm ~name:"T" ())) > 0)

let test_api_term_introspection () =
  let tm = TermManager.mk_tm () in
  let int_sort = Sort.mk_int_sort tm in
  let x = Term.mk_const_s tm int_sort "x" in
  let y = Term.mk_const_s tm int_sort "y" in
  let zero = Term.mk_int tm 0 in
  let one = Term.mk_int tm 1 in
  is_true "has symbol" (Term.has_symbol x);
  check string "symbol" "x" (Term.get_symbol x);
  let sum = Term.mk_term tm Kind.Add [| x; one |] in
  check int "num children" 2 (Term.get_num_children sum);
  is_true "first child" (Term.equal (Term.get_child sum 0) x);
  let sum' = Term.substitute sum x y in
  check string "substituted term" "(+ y 1)" (Term.to_string sum');
  let conj = Term.and_term (Term.eq_term x zero) (Term.eq_term y one) in
  is_true "has operator" (Term.has_op conj);
  is_true "operator kind" (Op.kind (Term.get_op conj) = Kind.And)

let test_api_op () =
  let tm = TermManager.mk_tm () in
  let extract = Op.mk_op tm Kind.Bitvector_extract [| 7; 0 |] in
  is_true "is indexed" (Op.is_indexed extract);
  check int "num indices" 2 (Op.get_num_indices extract);
  check string "first index" "7" (Term.to_string (Op.get_index extract 0))

let test_api_datatypes () =
  let tm = TermManager.mk_tm () in
  let solver = Solver.mk_solver tm in
  let int_sort = Sort.mk_int_sort tm in
  let nil = DatatypeConstructorDecl.mk tm "nil" in
  let cons = DatatypeConstructorDecl.mk tm "cons" in
  DatatypeConstructorDecl.add_selector cons "head" int_sort;
  DatatypeConstructorDecl.add_selector_self cons "tail";
  let list_sort = Solver.declare_datatype solver "List" [| nil; cons |] in
  let dt = Datatype.of_sort list_sort in
  check string "datatype name" "List" (Datatype.get_name dt);
  check int "num constructors" 2 (Datatype.get_num_constructors dt);
  let cons = Datatype.get_constructor dt "cons" in
  check int "num selectors" 2 (DatatypeConstructor.get_num_selectors cons);
  check string "selector name" "head"
    (DatatypeSelector.get_name (DatatypeConstructor.get_selector cons "head"));
  force_gc ()

let test_api_define_fun_rec () =
  let tm = TermManager.mk_tm () in
  let solver = Solver.mk_solver tm in
  let int_sort = Sort.mk_int_sort tm in
  let x = Term.mk_const_s tm int_sort "x" in
  let zero = Term.mk_int tm 0 in
  let pred = Term.mk_term tm Kind.Geq [| x; zero |] in
  let bx = Term.mk_var_s tm int_sort "bx" in
  ignore (Solver.define_fun_rec solver "id_rec" [| bx |] int_sort bx);
  Solver.assert_formula solver pred;
  let assertions = Solver.get_assertions solver in
  is_true "assertion is present" (Array.exists (Term.equal pred) assertions);
  is_true "logic is not set" (not (Solver.is_logic_set solver))

let test_api_option_info () =
  let tm = TermManager.mk_tm () in
  let solver = Solver.mk_solver tm in
  let oi = Solver.get_option_info solver "produce-proofs" in
  is_true "option info has a representation"
    (String.length (OptionInfo.to_string oi) > 0);
  is_true "option info is bool" (OptionInfo.is_bool oi);
  ignore (OptionInfo.bool_value oi);
  raises_error "unknown option" (fun () ->
    Solver.get_option_info solver "not-an-option" );
  force_gc ()

let test_api_statistics () =
  let tm = TermManager.mk_tm () in
  let solver = Solver.mk_solver tm in
  let stats = Solver.get_statistics solver in
  is_true "statistics has a representation"
    (String.length (Statistics.to_string stats) > 0);
  ignore (Statistics.entries stats);
  force_gc ()

let test_api_unsat_core_proof () =
  let tm = TermManager.mk_tm () in
  let solver = Solver.mk_solver tm in
  Solver.set_option solver "produce-proofs" "true";
  Solver.set_option solver "produce-unsat-assumptions" "true";
  Solver.set_option solver "incremental" "true";
  let int_sort = Sort.mk_int_sort tm in
  let x = Term.mk_const_s tm int_sort "x" in
  let zero = Term.mk_int tm 0 in
  Solver.assert_formula solver (Term.mk_term tm Kind.Geq [| x; zero |]);
  let assumption = Term.mk_term tm Kind.Lt [| x; zero |] in
  let res = Solver.check_sat_assuming solver [| assumption |] in
  is_true "is unsat" (Result.is_unsat res);
  is_true "result is not null" (not (Result.is_null res));
  check int "unsat assumptions" 1
    (Array.length (Solver.get_unsat_assumptions solver));
  let proofs = Solver.get_proof solver in
  is_true "proof is non-empty" (Array.length proofs > 0);
  is_true "proof has a representation"
    (String.length (Solver.proof_to_string solver proofs.(0)) > 0);
  force_gc ()

let () =
  Alcotest.run "cvc5"
    [ ("trivial", [ test_case "trivial sat" `Quick test_trivial ])
    ; ( "terms"
      , [ test_case "simplification" `Quick test_terms_simplification
        ; test_case "not equal" `Quick test_terms_not_equal
        ; test_case "kind" `Quick test_terms_kind
        ; test_case "check sat assuming" `Quick test_terms_check_sat_assuming
        ; test_case "constant name clash" `Quick test_const_s_name_clash
        ; test_case "constant sort clash" `Quick test_const_s_same_sort_name
        ; test_case "term table" `Quick test_term_table
        ] )
    ; ( "val_interp"
      , [ test_case "int" `Quick test_val_interp_int
        ; test_case "real" `Quick test_val_interp_real
        ; test_case "bool" `Quick test_val_interp_bool
        ; test_case "string" `Quick test_val_interp_string
        ; test_case "uint64" `Quick test_get_uint64
        ; test_case "exact rational" `Quick test_real_s
        ; test_case "big int" `Quick test_big_int
        ; test_case "unicode string" `Quick test_unicode_string
        ; test_case "embedded NUL" `Quick test_embedded_nul
        ; test_case "unicode with escapes" `Quick test_unicode_escapes
        ; test_case "invalid UTF-8" `Quick test_invalid_utf8
        ] )
    ; ("sorts", [ test_case "bit-vector size" `Quick test_bv_size ])
    ; ("fp", [ test_case "floating-point value" `Quick test_get_fp ])
    ; ( "model"
      , [ test_case "model generation" `Quick test_model
        ; test_case "get_values" `Quick test_get_values
        ; test_case "model array lengths" `Quick test_get_model_lengths
        ] )
    ; ( "function_sort"
      , [ test_case "function sort and apply_uf" `Quick test_function_sort ] )
    ; ( "arrays"
      , [ test_case "select, store" `Quick test_arrays
        ; test_case "array model" `Quick test_array_model
        ] )
    ; ("reset", [ test_case "solver reset" `Quick test_reset ])
    ; ( "errors"
      , [ test_case "Cvc5.Error" `Quick test_error_exception
        ; test_case "failed construction" `Quick test_failed_construction
        ] )
    ; ("results", [ test_case "view" `Quick test_result_view ])
    ; ( "api"
      , [ test_case "sorts" `Quick test_api_sorts
        ; test_case "term introspection" `Quick test_api_term_introspection
        ; test_case "operator" `Quick test_api_op
        ; test_case "datatypes" `Quick test_api_datatypes
        ; test_case "recursive definitions" `Quick test_api_define_fun_rec
        ; test_case "option info" `Quick test_api_option_info
        ; test_case "statistics" `Quick test_api_statistics
        ; test_case "unsat assumptions and proofs" `Quick
            test_api_unsat_core_proof
        ] )
    ; ( "lifetime"
      , [ test_case "GC stress" `Quick test_gc_stress
        ; test_case "sorts and ops outlive the TermManager" `Quick
            test_sort_op_outlive_tm
        ; test_case "scoped lifetime" `Quick test_scoped_lifetime
        ] )
    ]
