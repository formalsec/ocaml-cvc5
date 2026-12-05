(* SPDX-License-Identifier: MIT *)
(* Copyright (C) 2024-2025 formalsec *)
(* Written by Joao Pereira *)

exception Error of string

let _ = Callback.register_exception "cvc5Exception" (Error "")

module Kind = Cvc5_enums.Kind
module RoundingMode = Cvc5_enums.RoundingMode

module TermManager = struct
  type tm = Cvc5_external.term_manager

  type t = tm

  let mk_tm = Cvc5_external.new_term_manager

  let with_tm f = f (mk_tm ())
end

module Sort = struct
  type sort = Cvc5_external.sort

  type t = sort

  let equal = Cvc5_external.sort_equal

  let to_string = Cvc5_external.sort_to_string

  let mk_bool_sort = Cvc5_external.get_boolean_sort

  let mk_int_sort = Cvc5_external.get_integer_sort

  let mk_real_sort = Cvc5_external.get_real_sort

  let mk_string_sort = Cvc5_external.get_string_sort

  let mk_regexp_sort = Cvc5_external.get_regexp_sort

  let mk_bv_sort = Cvc5_external.mk_bitvector_sort

  let bv_size = Cvc5_external.sort_get_bv_size

  let mk_rm_sort = Cvc5_external.get_rm_sort

  let mk_fp_sort = Cvc5_external.mk_fp_sort

  let mk_seq_sort = Cvc5_external.mk_seq_sort

  let mk_uninterpreted_sort = Cvc5_external.mk_uninterpreted_sort

  let mk_array_sort = Cvc5_external.mk_array_sort

  let is_array = Cvc5_external.sort_is_array

  let array_index_sort = Cvc5_external.sort_get_array_index_sort

  let array_element_sort = Cvc5_external.sort_get_array_element_sort

  let mk_function_sort = Cvc5_external.mk_function_sort
end

module Op = struct
  type op = Cvc5_external.op

  type t = op

  let mk_op tm kind args = Cvc5_external.mk_op tm (Kind.to_cpp kind) args

  let equal = Cvc5_external.op_equal

  let to_string = Cvc5_external.op_to_string

  let is_indexed = Cvc5_external.op_is_indexed

  (* let get_index = Cvc5_external.op_get_index *)

  let kind o = Kind.of_cpp @@ Cvc5_external.op_get_kind o

  let hash = Cvc5_external.op_hash

  let get_num_indices = Cvc5_external.op_get_num_indices
end

module Term = struct
  type term = Cvc5_external.term

  type t = term

  let id = Cvc5_external.term_id

  let equal = Cvc5_external.term_equal

  let hash t = id t

  module Table = Hashtbl.Make (struct
    type t = term

    let equal t1 t2 = equal t1 t2

    let hash t = id t
  end)

  let kind t = Kind.of_cpp @@ Cvc5_external.term_kind t

  let sort = Cvc5_external.term_sort

  let children = Cvc5_external.term_get_children

  let is_const_array = Cvc5_external.term_is_const_array

  let get_const_array_base = Cvc5_external.term_get_const_array_base

  (* read every (store a i v), accumulate (i,v), call recursively on a, until
     (const d) is found, return ([ (in, vn); ...; (i1, v1) ], d), representing an
     array model of the form (store ... (store (const d) i1 v1) ... in vn) *)
  let rec get_array_aux acc t =
    if is_const_array t then (List.rev acc, get_const_array_base t)
    else if Cvc5_external.term_kind t = Kind.to_cpp Kind.Store then
      let c = children t in
      get_array_aux ((c.(1), c.(2)) :: acc) c.(0)
    else raise (Error "Term.get_array: not an array value")

  let get_array t = get_array_aux [] t

  let to_string = Cvc5_external.term_to_string

  let mk_const = Cvc5_external.mk_const

  let mk_const_s = Cvc5_external.mk_const_s

  let mk_var = Cvc5_external.mk_var

  let mk_var_s = Cvc5_external.mk_var_s

  let mk_term (tm : TermManager.tm) (k : Kind.t) (terms : term array) =
    Cvc5_external.mk_term tm (Kind.to_cpp k) terms

  let mk_term_1 (tm : TermManager.tm) (k : Kind.t) (t1 : term) =
    Cvc5_external.mk_term_1 tm (Kind.to_cpp k) t1

  let mk_term_2 (tm : TermManager.tm) (k : Kind.t) (t1 : term) (t2 : term) =
    Cvc5_external.mk_term_2 tm (Kind.to_cpp k) t1 t2

  let mk_term_3 (tm : TermManager.tm) (k : Kind.t) (t1 : term) (t2 : term)
    (t3 : term) =
    Cvc5_external.mk_term_3 tm (Kind.to_cpp k) t1 t2 t3

  let mk_term_op (tm : TermManager.tm) (op : Op.op) (terms : term array) =
    Cvc5_external.mk_term_op tm op terms

  let mk_true = Cvc5_external.mk_true

  let mk_false = Cvc5_external.mk_false

  let mk_bool = Cvc5_external.mk_bool

  let mk_int = Cvc5_external.mk_int

  let mk_int_s = Cvc5_external.mk_integer_s

  let mk_string tm ?(useEscSequences = false) s =
    Cvc5_external.mk_string tm s useEscSequences

  let mk_real_s = Cvc5_external.mk_real_s

  let mk_real_i = Cvc5_external.mk_real_i

  let mk_real = Cvc5_external.mk_real

  let mk_bv = Cvc5_external.mk_bv

  let mk_bv_s = Cvc5_external.mk_bv_s

  let mk_rm (tm : TermManager.tm) (rm : RoundingMode.t) =
    Cvc5_external.mk_roundingmode tm (RoundingMode.to_cpp rm)

  let mk_fp = Cvc5_external.mk_fp

  let mk_fp_from_terms = Cvc5_external.mk_fp_terms

  let mk_fp_pos_inf = Cvc5_external.mk_fp_pos_inf

  let mk_fp_neg_inf = Cvc5_external.mk_fp_neg_inf

  let mk_fp_nan = Cvc5_external.mk_fp_nan

  let mk_fp_pos_zero = Cvc5_external.mk_fp_pos_zero

  let mk_fp_neg_zero = Cvc5_external.mk_fp_neg_zero

  let is_int = Cvc5_external.term_is_int_val

  let is_real = Cvc5_external.term_is_real_val

  let is_string = Cvc5_external.term_is_string_val

  let is_bv = Cvc5_external.term_is_bv_val

  let is_int32 = Cvc5_external.term_is_int32_val

  let is_int64 = Cvc5_external.term_is_int64_val

  let is_uint32 = Cvc5_external.term_is_uint32_val

  let is_uint64 = Cvc5_external.term_is_uint64_val

  let is_rm = Cvc5_external.term_is_rm_val

  let is_fp = Cvc5_external.term_is_fp_val

  let is_bool = Cvc5_external.term_is_bool_val

  let get_int_s = Cvc5_external.term_get_int_val

  let get_int t = int_of_string (get_int_s t)

  let get_real_s = Cvc5_external.term_get_real_val

  let get_real t =
    (* cvc5 returns the value in fraction format, e.g. "1/2" or "-3/1". *)
    match String.split_on_char '/' (get_real_s t) with
    | [ numerator; denominator ] ->
      float_of_string numerator /. float_of_string denominator
    | representation ->
      raise
        (Error
           ( "Term.get_real: unexpected representation: "
           ^ String.concat "/" representation ) )

  let get_string = Cvc5_external.term_get_string_val

  let get_int32 = Cvc5_external.term_get_int32_val

  let get_int64 = Cvc5_external.term_get_int64_val

  let get_bv = Cvc5_external.term_get_bv_val

  let get_uint32 = Cvc5_external.term_get_uint32_val

  let get_uint64 = Cvc5_external.term_get_uint64_val

  let get_rm t = RoundingMode.of_cpp @@ Cvc5_external.term_get_rm_val t

  let get_fp = Cvc5_external.term_get_fp_val

  let get_bool = Cvc5_external.term_get_bool_val
end

module Result = struct
  type result = Cvc5_external.result

  type t = result

  type sat =
    | Sat
    | Unsat
    | Unknown

  let equal = Cvc5_external.result_equal

  let to_string = Cvc5_external.result_to_string

  let is_sat = Cvc5_external.result_is_sat

  let is_unsat = Cvc5_external.result_is_unsat

  let is_unknown = Cvc5_external.result_is_unknown

  let view r = if is_sat r then Sat else if is_unsat r then Unsat else Unknown
end

module Grammar = struct
  type grammar = Cvc5_external.grammar

  type t = grammar

  let add_rules = Cvc5_external.grammar_add_rules
end

module SynthResult = struct
  type synthresult = Cvc5_external.synthresult

  type t = synthresult

  let is_null = Cvc5_external.synth_is_null

  let has_solution = Cvc5_external.synth_has_solution

  let has_no_solution = Cvc5_external.synth_has_no_solution

  let is_unknown = Cvc5_external.synth_is_unknown

  let to_string = Cvc5_external.synth_to_string
end

module Solver = struct
  type solver = Cvc5_external.solver

  type t = solver

  let mk_solver ?logic tm =
    let slv = Cvc5_external.new_solver tm in
    match logic with
    | None -> slv
    | Some logic ->
      Cvc5_external.set_logic slv logic;
      slv

  let with_solver ?logic tm f = f (mk_solver ?logic tm)

  let assert_formula = Cvc5_external.assert_formula

  let check_sat = Cvc5_external.check_sat

  let check_sat_assuming = Cvc5_external.check_sat_assuming

  let set_logic = Cvc5_external.set_logic

  let set_option = Cvc5_external.set_option

  let simplify = Cvc5_external.simplify

  let push = Cvc5_external.push

  let pop = Cvc5_external.pop

  let reset = Cvc5_external.reset_assertions

  let get_value = Cvc5_external.solver_get_value

  let get_values = Cvc5_external.solver_get_values

  let get_model_domain_elements = Cvc5_external.solver_get_model_domain_elements

  let get_unsat_core = Cvc5_external.solver_get_unsat_core

  let get_model = Cvc5_external.solver_get_model

  let declare_fun = Cvc5_external.solver_declare_fun

  let define_fun = Cvc5_external.solver_define_fun

  let mk_grammar = Cvc5_external.solver_mk_grammar

  let synth_fun (a : solver) (b : TermManager.tm) (c : string)
    (d : Term.term array) (e : Sort.sort) (grammar : Grammar.grammar option) =
    match grammar with
    | Some f -> Cvc5_external.solver_synth_fun_with_grammar a b c d e f
    | None -> Cvc5_external.solver_synth_fun_no_grammar a b c d e

  let declare_sygus_var = Cvc5_external.solver_declare_sygus_var

  let add_sygus_constraint = Cvc5_external.solver_add_sygus_constraint

  let add_sygus_assume = Cvc5_external.solver_add_sygus_assume

  let check_synth = Cvc5_external.solver_check_synth

  let get_synth_solution = Cvc5_external.solver_get_synth_solution

  let get_synth_solutions solver = Array.map (get_synth_solution solver)
end
