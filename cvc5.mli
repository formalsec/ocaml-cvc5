(* SPDX-License-Identifier: MIT *)
(* Copyright (C) 2024-2025 formalsec *)
(* Written by Joao Pereira *)

exception Error of string

module Kind = Cvc5_enums.Kind
module RoundingMode = Cvc5_enums.RoundingMode
module UnknownExplanation = Cvc5_enums.UnknownExplanation
module BlockModelsMode = Cvc5_enums.BlockModelsMode
module LearnedLitType = Cvc5_enums.LearnedLitType
module ProofComponent = Cvc5_enums.ProofComponent
module ProofFormat = Cvc5_enums.ProofFormat
module FindSynthTarget = Cvc5_enums.FindSynthTarget
module OptionCategory = Cvc5_enums.OptionCategory
module InputLanguage = Cvc5_enums.InputLanguage
module SkolemId = Cvc5_enums.SkolemId
module SortKind = Cvc5_enums.SortKind

module TermManager : sig
  type tm

  type t = tm

  (** TermManager instance constructor. *)
  val mk_tm : unit -> t

  (** Run [f] with a fresh term manager. *)
  val with_tm : (t -> 'a) -> 'a
end

module rec Sort : sig
  type sort

  type t = sort

  (** Comparison for structural equality. *)
  val equal : t -> t -> bool

  (** Get a string representation of the sort. *)
  val to_string : t -> string

  (** Get the Boolean sort. *)
  val mk_bool_sort : TermManager.t -> t

  (** Get the Integer sort. *)
  val mk_int_sort : TermManager.t -> t

  (** Get the Real sort. *)
  val mk_real_sort : TermManager.t -> t

  (** Get the String sort. *)
  val mk_string_sort : TermManager.t -> t

  (** Get the RegExp sort. *)
  val mk_regexp_sort : TermManager.t -> t

  (** Create a bit-vector sort.

      Parameters: - The bit-width of the bit-vector sort. *)
  val mk_bv_sort : TermManager.t -> int -> t

  (** Get the bit-width of the bit-vector sort. *)
  val bv_size : t -> int

  (** Get the rounding mode sort. *)
  val mk_rm_sort : TermManager.t -> t

  (** Create a floating-point sort.

      Parameters: – The bit-width of the exponent of the floating-point sort.
      - The bit-width of the significand of the floating-point sort. *)
  val mk_fp_sort : TermManager.t -> int -> int -> t

  (** Create a sequence sort.

      Parameters: - The sort of the sequence elements. *)
  val mk_seq_sort : TermManager.t -> t -> t

  (** Create an uninterpreted sort.

      Parameters: - The name of the sort. *)
  val mk_uninterpreted_sort : TermManager.t -> string -> t

  (** Create an array sort.

      Parameters:
      - The array index sort.
      - The array element sort. *)
  val mk_array_sort : TermManager.t -> t -> t -> t

  (** Create a parameter sort.

      Parameters: - The name of the sort. *)
  val mk_param_sort : TermManager.t -> ?name:string -> unit -> t

  (** Create an unresolved datatype sort.

      This is for creating yet unresolved sort placeholders for mutually
      recursive parametric datatypes.
      Parameters: - The symbol of the sort
      - The number of sort parameters of the sort *)
  val mk_unresolved_datatype_sort : TermManager.t -> string -> int -> t

  (** Create a finite-field sort from a given string of base n

      Parameters: - The modulus of the field. Must be prime.
      - The base of the string representation of size. *)
  val mk_finite_field_sort : TermManager.t -> string -> int -> t

  (** Create a datatype sort.

      Parameters: – The datatype declaration from which the sort is created. *)
  val mk_datatype_sort : TermManager.t -> DatatypeDecl.t -> t

  (** Create a predicate sort.

      This is equivalent to calling mkFunctionSort() with the Boolean sort as
      the codomain. Parameters: - The list of sorts of the predicate. *)
  val mk_predicate_sort : TermManager.t -> t array -> t

  (** Create a record sort.

      Parameters: - The list of fields of the record. *)
  val mk_record_sort : TermManager.t -> (string * t) array -> t

  (** Create a set sort.

      Parameters: - The sort of the set elements. *)
  val mk_set_sort : TermManager.t -> t -> t

  (** Create a bag sort.

      Parameters: - The sort of the bag elements. *)
  val mk_bag_sort : TermManager.t -> t -> t

  (** Create an abstract sort. An abstract sort represents a sort for a given
      kind whose parameters and arguments are unspecified.

      The kind k must be the kind of a sort that can be abstracted, i.e., a sort
      that has indices or argument sorts. For example, ARRAY_SORT and
      BITVECTOR_SORT can be passed as the kind k to this function, while
      INTEGER_SORT and STRING_SORT cannot.

      Parameters: - The kind of the abstract sort. *)
  val mk_abstract_sort : TermManager.t -> SortKind.t -> t

  (** Create an uninterpreted sort constructor sort.

      An uninterpreted sort constructor is an uninterpreted sort with arity > 0.

      Parameters: - The arity of the sort (must be > 0).
      - The symbol of the sort. *)
  val mk_uninterpreted_sort_constructor_sort :
    TermManager.t -> int -> ?symbol:string -> unit -> t

  (** Create a tuple sort.

      Parameters: - The sorts of the elements of the tuple. *)
  val mk_tuple_sort : TermManager.t -> t array -> t

  (** Create a nullable sort.

      Parameters: - The sort of the element of the nullable. *)
  val mk_nullable_sort : TermManager.t -> t -> t

  (** Determine if this is the null sort.*)
  val is_null : t -> bool

  (** Determine if this is the boolean sort (SMT-LIB: Bool). *)
  val is_bool : t -> bool

  (** Determine if this is the integer sort (SMT-LIB: Int). *)
  val is_int : t -> bool

  (** Determine if this is the real sort (SMT-LIB: Real). *)
  val is_real : t -> bool

  (** Determine if this is the string sort (SMT-LIB: String). *)
  val is_string : t -> bool

  (** Determine if this is the regular expression sort (SMT-LIB: RegLan). *)
  val is_regexp : t -> bool

  (** Determine if this is the rounding mode sort (SMT-LIB: RoundingMode). *)
  val is_rm : t -> bool

  (** Determine if this is a bit-vector sort (SMT-LIB: _ BitVec i). *)
  val is_bv : t -> bool

  (** Determine if this is a floating-point sort (SMT-LIB: _ FloatingPoint eb
      sb). *)
  val is_fp : t -> bool

  (** Determine if this is a datatype sort. *)
  val is_datatype : t -> bool

  (** Determine if this is a datatype constructor sort. *)
  val is_datatype_constructor : t -> bool

  (** Determine if this is a datatype selector sort. *)
  val is_datatype_selector : t -> bool

  (** Determine if this is a datatype tester sort. *)
  val is_datatype_tester : t -> bool

  (** Determine if this is a function sort. *)
  val is_fun : t -> bool

  (** Determine if this is a predicate sort.

      A predicate sort is a function sort that maps to the Boolean sort. All
      predicate sorts are also function sorts. *)
  val is_pred : t -> bool

  (** Determine if this is a tuple sort. *)
  val is_tuple : t -> bool

  (** Determine if this is a nullable sort. *)
  val is_nullable : t -> bool

  (** Determine if this is a record sort. *)
  val is_record : t -> bool

  (** Determine if this is an array sort. *)
  val is_array : t -> bool

  (** Get the index sort of an array sort. *)
  val array_index_sort : t -> t

  (** Get the element sort of an array sort. *)
  val array_element_sort : t -> t

  (** Create a function sort.

      Parameters: - The domain sorts of the function.
      - The codomain sort of the function. *)
  val mk_function_sort : TermManager.t -> t array -> t -> t

  (** Determine if this is a finite field sort. *)
  val is_finite_field : t -> bool

  (** Determine if this is a Set sort. *)
  val is_set : t -> bool

  (** Determine if this is a Bag sort. *)
  val is_bag : t -> bool

  (** Determine if this is a Sequence sort. *)
  val is_seq : t -> bool

  (** Determine if this is an abstract sort. *)
  val is_abstract : t -> bool

  (** Determine if this is an uninterpreted sort. *)
  val is_uninterpreted : t -> bool

  (** Determine if this is an uninterpreted sort constructor.

      An uninterpreted sort constructor has arity > 0 and can be instantiated to
      construct uninterpreted sorts with given sort parameters.*)
  val is_uninterpreted_sort_constructor : t -> bool

  (** Determine if this is an instantiated (parametric datatype or uninterpreted
      sort constructor) sort.

      An instantiated sort is a sort that has been constructed from
      instantiating a sort with sort arguments. *)
  val is_instantiated : t -> bool

  (** Get the associated uninterpreted sort constructor of an instantiated
      uninterpreted sort. *)
  val get_uninterpreted_sort_constructor : t -> t

  (** Instantiate a parameterized datatype sort or uninterpreted sort
      constructor sort. *)
  val instantiate : t -> t array -> t

  (** Get the sorts used to instantiate the sort parameters of a parametric sort
      (parametric datatype or uninterpreted sort constructor sort) *)
  val get_instantiated_parameters : t -> t array

  (** Substitution of Sorts.

      Note that this replacement is applied during a pre-order traversal and only once to the sort. It is not run until fix point.
      For example, (Array A B).substitute({A, C}, {(Array C D), (Array A B)})
      will return (Array (Array C D) B). *)
  val substitute : t -> t -> t -> t

  (** Simultaneous substitution of Sorts.

      Note that this replacement is applied during a pre-order traversal and
      only once to the sort. It is not run until fix point. In the case that
      sorts contains duplicates, the replacement earliest in the vector takes
      priority. *)
  val substitute_many : t -> t array -> t array -> t
end

and DatatypeDecl : sig
  type datatype_decl

  type t = datatype_decl

  val mk :
       ?params:Sort.t array
    -> ?isCoDatatype:bool
    -> TermManager.t
    -> string
    -> t

  val equal : t -> t -> bool

  val add_constructor :
    t -> DatatypeConstructorDecl.t -> unit

  val get_num_constructors : t -> int

  val is_parametric : t -> bool

  val is_resolved : t -> bool

  val is_null : t -> bool

  val to_string : t -> string

  val get_name : t -> string
end

and DatatypeConstructorDecl : sig
  type datatype_constructor_decl

  type t = datatype_constructor_decl

  val mk : TermManager.t -> string -> t

  val equal : t -> t -> bool

  val add_selector : t -> string -> Sort.t -> unit

  val add_selector_self : t -> string -> unit

  val add_selector_unresolved :
    t -> string -> string -> unit

  val is_null : t -> bool

  val to_string : t -> string
end

module Op : sig
  type op

  type term

  type t = op

  (** Create operator of Kind:
      - [BITVECTOR_EXTRACT]
      - [BITVECTOR_REPEAT]
      - [BITVECTOR_ROTATE_LEFT]
      - [BITVECTOR_ROTATE_RIGHT]
      - [BITVECTOR_SIGN_EXTEND]
      - [BITVECTOR_ZERO_EXTEND]
      - [DIVISIBLE]
      - [FLOATINGPOINT_TO_FP_FROM_FP]
      - [FLOATINGPOINT_TO_FP_FROM_IEEE_BV]
      - [FLOATINGPOINT_TO_FP_FROM_REAL]
      - [FLOATINGPOINT_TO_FP_FROM_SBV]
      - [FLOATINGPOINT_TO_FP_FROM_UBV]
      - [FLOATINGPOINT_TO_SBV]
      - [FLOATINGPOINT_TO_UBV]
      - [INT_TO_BITVECTOR]
      - [TUPLE_PROJECT]

      Parameters: - The kind of the operator.
      - The arguments (indices) of the operator. *)
  val mk_op : TermManager.t -> Kind.t -> int array -> t

  (** Syntactic equality operator. *)
  val equal : t -> t -> bool

  (** Get the string representation of the operator. *)
  val to_string : t -> string

  (** Determine if the operator is indexed. *)
  val is_indexed : t -> bool

  val get_index : t -> int -> term

  (** Get the kind of the operator. *)
  val kind : t -> Kind.t

  (** Hash function for Ops. *)
  val hash : t -> int

  (** Get the number of indices of the operator. *)
  val get_num_indices : t -> int
end

module Term : sig
  type term = Op.term

  type t = term

  (** Get the id of the term. *)
  val id : t -> int

  (** Syntactic equality operator. *)
  val equal : t -> t -> bool

  (** Hash function for terms. *)
  val hash : t -> int

  (** Hash table keyed by syntactic term equality. *)
  module Table : Hashtbl.S with type key = t

  (** Get the kind of the term. *)
  val kind : t -> Kind.t

  (** Get the sort of the term. *)
  val sort : t -> Sort.t

  (** Get the children of the term. *)
  val children : t -> t array

  (** Determine if the term is a constant array. *)
  val is_const_array : t -> bool

  (** Get the element value of a constant array.

      Requires that the term is a constant array. *)
  val get_const_array_base : t -> t

  (** Decompose an array model value, e.g. one obtained from
      {!Solver.get_value}, into its list of entries and its default value.

      An array value is a chain of stores on top of a constant array:
      [(store ... (store ((as const (Array I E)) d) i1 v1) ... in vn)]. The
      result is [([ (in, vn); ...; (i1, v1) ], d)].

      Raises [Error] if the term is not of that shape. *)
  val get_array : t -> (t * t) list * t

  (** Get the string representation of the term. *)
  val to_string : t -> string

  (** Create a free constant.

      Parameters: - The sort of the constant *)
  val mk_const : TermManager.t -> Sort.t -> t

  (** Create a named free constant.

      Parameters: - The sort of the constant
      - The name of the constant *)
  val mk_const_s : TermManager.t -> Sort.t -> string -> t

  (** Create a bound variable to be used in a binder (i.e., a quantifier, a
      lambda, or a witness binder).

      Parameters: - The sort of the variable *)
  val mk_var : TermManager.t -> Sort.t -> t

  (** Create a named bound variable to be used in a binder (i.e., a quantifier,
      a lambda, or a witness binder).

      Parameters: - The sort of the variable
      - The name of the variable *)
  val mk_var_s : TermManager.t -> Sort.t -> string -> t

  (** Create n-ary term of given kind.

      Parameters: - The kind of the term
      - The children of the term *)
  val mk_term : TermManager.t -> Kind.t -> t array -> t

  (** Create a unary term of a given kind.

      Parameters: - The kind of the term
      - The child of the term *)
  val mk_term_1 : TermManager.t -> Kind.t -> t -> t

  (** Create a binary term of a given kind.

      Parameters: - The kind of the term
      - The children of the term *)
  val mk_term_2 : TermManager.t -> Kind.t -> t -> t -> t

  (** Create a ternary term of a given kind.

      Parameters: - The kind of the term
      - The children of the term *)
  val mk_term_3 : TermManager.t -> Kind.t -> t -> t -> t -> t

  (** Create n-ary term of a given kind from a given operator.

      Parameters: - The operator
      - The children of the term *)
  val mk_term_op : TermManager.t -> Op.t -> t array -> t

  (** Create a Boolean true constant. *)
  val mk_true : TermManager.t -> t

  (** Create a Boolean false constant. *)
  val mk_false : TermManager.t -> t

  (** Create a Boolean constant.

      Parameters: - The value of the constant *)
  val mk_bool : TermManager.t -> bool -> t

  (** Create an integer constant.

      Parameters: - The value of the constant *)
  val mk_int : TermManager.t -> int -> t

  (** Create an integer constant from its decimal string representation.

      Unlike {!mk_int}, this does not limit the value to the range of an OCaml
      [int], so it can represent arbitrary-precision SMT integers. *)
  val mk_int_s : TermManager.t -> string -> t

  (** Create a String constant from a UTF-8 string, which may contain SMT-LIB
      compatible escape sequences like [\u1234] to encode unicode characters.

      Parameters: - The string this constant represents
      - (optional) A boolean that determines whether the escape sequences in the
        string should be converted to the corresponding unicode character.

      {!get_string} returns a UTF-8 string. *)
  val mk_string : TermManager.t -> ?useEscSequences:bool -> string -> t

  (** Create a real constant from a string.

      Parameters: - The string representation of the constant, may represent an
      integer (e.g., "123") or a real constant (e.g., "12.34" or "12/34") *)
  val mk_real_s : TermManager.t -> string -> t

  (** Create a real constant from an integer.

      Parameters: - The value of the constant *)
  val mk_real_i : TermManager.t -> int64 -> t

  (** Create a real constant from a rational.

      Parameters: - The value of the numerator
      - The value of the denominator *)
  val mk_real : TermManager.t -> int64 -> int64 -> t

  (** Create a bit-vector constant of a given size and value.

      Parameters: - The bit-width of the bit-vector sort
      - The value of the constant *)
  val mk_bv : TermManager.t -> int -> int64 -> t

  (** Create a bit-vector constant of a given bit-width from a given string of
      base [2], [10], or [16].

      Parameters: - The bit-width of the constant
      - The string representation of the constant
      - The base of the string representation ([2] for binary, [10] for decimal,
        and [16] for hexadecimal) *)
  val mk_bv_s : TermManager.t -> int -> string -> int -> t

  (** Create a rounding mode value.

      Parameters: - The floating-point rounding mode this constant represents *)
  val mk_rm : TermManager.t -> RoundingMode.t -> t

  (** Create a floating-point value from a bit-vector given in IEEE-754 format.

      Parameters: - Size of the exponent
      - Size of the significand
      - Value of the floating-point constant as a bit-vector term *)
  val mk_fp : TermManager.t -> int -> int -> t -> t

  (** Create a floating-point value from its three IEEE-754 bit-vector value
      components (sign bit, exponent, significand)

      Parameters: - The bit-vector representing the sign bit
      - The bit-vector representing the exponent
      - The bit-vector representing the significand *)
  val mk_fp_from_terms : TermManager.t -> t -> t -> t -> t

  (** Create a positive infinity floating-point constant (SMT-LIB: +oo).

      Parameters: - Number of bits in the exponent
      - Number of bits in the significand *)
  val mk_fp_pos_inf : TermManager.t -> int -> int -> t

  (** Create a negative infinity floating-point constant (SMT-LIB: -oo).

      Parameters: - Number of bits in the exponent
      - Number of bits in the significand *)
  val mk_fp_neg_inf : TermManager.t -> int -> int -> t

  (** Create a not-a-number floating-point constant (SMT-LIB: NaN).

      Parameters: - Number of bits in the exponent
      - Number of bits in the significand *)
  val mk_fp_nan : TermManager.t -> int -> int -> t

  (** Create a positive zero floating-point constant (SMT-LIB: +zero).

      Parameters: - Number of bits in the exponent
      - Number of bits in the significand *)
  val mk_fp_pos_zero : TermManager.t -> int -> int -> t

  (** Create a negative zero floating-point constant (SMT-LIB: -zero).

      Parameters: - Number of bits in the exponent
      - Number of bits in the significand *)
  val mk_fp_neg_zero : TermManager.t -> int -> int -> t

  (** Create a skolem.

      Parameters: - The skolem identifier.
      - The indices of the skolem. *)
  val mk_skolem : TermManager.t -> SkolemId.t -> t array -> t

  (** Determine if the term is an [int] value. *)
  val is_int : t -> bool

  (** Determine if the term is a real value. *)
  val is_real : t -> bool

  (** Determine if the term is a [string] value. *)
  val is_string : t -> bool

  (** Determine if the term is a [bool] value. *)
  val is_bool : t -> bool

  (** Determine if the term is a [int32] value. *)
  val is_int32 : t -> bool

  (** Determine if the term is a bit-vector value. *)
  val is_bv : t -> bool

  (** Determine if the term is a [int64] value. *)
  val is_int64 : t -> bool

  (** Determine if the term is a uint32 value. *)
  val is_uint32 : t -> bool

  (** Determine if the term is a uint64 value. *)
  val is_uint64 : t -> bool

  (** Determine if the term is a floating-point rounding mode value. *)
  val is_rm : t -> bool

  (** Determine if a given term is a floating-point value. *)
  val is_fp : t -> bool

  (** Get the integer value as an OCaml [int].

      Raises [Failure] if the value does not fit in an OCaml [int]; use
      {!get_int_s} for arbitrary-precision integers. *)
  val get_int : t -> int

  (** Get the exact decimal string representation of an integer value. *)
  val get_int_s : t -> string

  (** Get the real value as a [float]. This is lossy for rationals that are not
      exactly representable. *)
  val get_real : t -> float

  (** Get the exact rational representation of a real value, e.g. ["1/2"]. *)
  val get_real_s : t -> string

  (** Get the string value. *)
  val get_string : t -> string

  (** Get the Boolean value. *)
  val get_bool : t -> bool

  (** Get the int32 value. *)
  val get_int32 : t -> int32

  (** Get the int64 value. *)
  val get_int64 : t -> int64

  (** Get the uint32 value. *)
  val get_uint32 : t -> int

  (** Get the uint64 value as an OCaml [int64].

      Values greater than [Int64.max_int] wrap around; use the string
      representation if that matters. *)
  val get_uint64 : t -> int64

  (** Get the string representation of the bit-vector value.

      Parameters: - Base. [2] for binary, [10] for decimal, and [16] for
      hexadecimal *)
  val get_bv : t -> int -> string

  (** Get the rounding mode value. *)
  val get_rm : t -> RoundingMode.t

  (** Get the representation of a floating-point value as a tuple of its
      exponent width, significand width and a bit-vector value term. *)
  val get_fp : t -> int * int * t

  val get_num_children : t -> int

  val get_child : t -> int -> t

  (** Get the number of indices for a skolem id.

      Parameters: - The skolem id. *)
  val get_num_indices_for_skolem_id : TermManager.t -> SkolemId.t -> int

  val substitute : t -> t -> t -> t

  val substitute_many : t -> t array -> t array -> t

  val has_op : t -> bool

  val get_op : t -> Op.t

  val has_symbol : t -> bool

  val get_symbol : t -> string

  val is_null : t -> bool

  val not_term : t -> t

  val and_term : t -> t -> t

  val or_term : t -> t -> t

  val xor_term : t -> t -> t

  val eq_term : t -> t -> t

  val imp_term : t -> t -> t

  val ite_term : t -> t -> t -> t
end

module Result : sig
  type result

  type t = result

  type sat =
    | Sat
    | Unsat
    | Unknown

  (** Operator overloading for equality of two results. *)
  val equal : t -> t -> bool

  (** Get the string representation of the result. *)
  val to_string : t -> string

  (** Determine if the result is SAT. *)
  val is_sat : t -> bool

  (** Determine if the result is UNSAT. *)
  val is_unsat : t -> bool

  (** Determine if the result is UNKNOWN. *)
  val is_unknown : t -> bool

  (** View the result as a plain OCaml variant. *)
  val view : t -> sat

  val is_null : t -> bool

  val get_unknown_explanation : t -> UnknownExplanation.t
end

module Grammar : sig
  type grammar

  type t = grammar

  val add_rule : t -> Term.t -> Term.t -> unit

  val add_rules : t -> Term.t -> Term.t array -> unit

  val add_any_constant : t -> Term.t -> unit

  val add_any_variable : t -> Term.t -> unit

  val is_null : t -> bool

  val to_string : t -> string
end

module SynthResult : sig
  type synthresult

  type t = synthresult

  val is_null : t -> bool

  val has_solution : t -> bool

  val has_no_solution : t -> bool

  val is_unknown : t -> bool

  val to_string : t -> string
end

module DatatypeSelector : sig
  type datatype_selector

  type t = datatype_selector

  val equal : t -> t -> bool

  val get_name : t -> string

  val get_term : t -> Term.t

  val get_updater_term : t -> Term.t

  val get_codomain_sort : t -> Sort.t

  val is_null : t -> bool

  val to_string : t -> string
end

module DatatypeConstructor : sig
  type datatype_constructor

  type t = datatype_constructor

  val equal : t -> t -> bool

  val get_name : t -> string

  val get_term : t -> Term.t

  val get_instantiated_term : t -> Sort.t -> Term.t

  val get_tester_term : t -> Term.t

  val get_num_selectors : t -> int

  val get_selector_at :
    t -> int -> DatatypeSelector.t

  val get_selector :
    t -> string -> DatatypeSelector.t

  val is_null : t -> bool

  val to_string : t -> string
end

module Datatype : sig
  type datatype

  type t = datatype

  val of_sort : Sort.t -> t

  val equal : t -> t -> bool

  val get_constructor_at :
    t -> int -> DatatypeConstructor.t

  val get_constructor :
    t -> string -> DatatypeConstructor.t

  val get_selector : t -> string -> DatatypeSelector.t

  val get_name : t -> string

  val get_num_constructors : t -> int

  val get_parameters : t -> Sort.t array

  val is_parametric : t -> bool

  val is_codatatype : t -> bool

  val is_tuple : t -> bool

  val is_record : t -> bool

  val is_finite : t -> bool

  val is_well_founded : t -> bool

  val is_null : t -> bool

  val to_string : t -> string
end

module Proof : sig
  type proof

  type t = proof

  val equal : t -> t -> bool

  val is_null : t -> bool

  val get_result : t -> Term.t

  val get_children : t -> t array

  val get_arguments : t -> Term.t array
end

module OptionInfo : sig
  type option_info

  type t = option_info

  val to_string : t -> string

  val name : t -> string

  val aliases : t -> string array

  val no_supports : t -> string array

  val set_by_user : t -> bool

  val category : t -> OptionCategory.t

  val is_bool : t -> bool

  val is_string : t -> bool

  val is_int : t -> bool

  val is_uint : t -> bool

  val is_double : t -> bool

  val is_mode : t -> bool

  val bool_value : t -> bool

  val string_value : t -> string

  val int_value : t -> int64

  val uint_value : t -> int64

  val double_value : t -> float
end

module Stat : sig
  type stat

  type t = stat

  val to_string : t -> string

  val is_internal : t -> bool

  val is_default : t -> bool

  val is_int : t -> bool

  val get_int : t -> int64

  val is_double : t -> bool

  val get_double : t -> float

  val is_string : t -> bool

  val get_string : t -> string

  val is_histogram : t -> bool

  val get_histogram : t -> (string * int64) array
end

module Statistics : sig
  type statistics

  type t = statistics

  val of_term_manager : TermManager.t -> t

  val to_string : t -> string

  val get : t -> string -> Stat.t

  val entries : t -> (string * Stat.t) array
end

module Solver : sig
  type solver

  type t = solver

  (** Solver instance constructor. *)
  val mk_solver : ?logic:string -> TermManager.t -> t

  (** Run [f] with a fresh solver. *)
  val with_solver : ?logic:string -> TermManager.t -> (t -> 'a) -> 'a

  (** Assert a formula to the solver.

      Parameters: - The formula to assert *)
  val assert_formula : t -> Term.t -> unit

  (** Check satisfiability. *)
  val check_sat : t -> Result.t

  (** Check satisfiability assuming a set of formulas.

      Parameters: - The set of formulas to assume *)
  val check_sat_assuming : t -> Term.t array -> Result.t

  val set_info : t -> string -> string -> unit

  (** Set the logic of the solver. *)
  val set_logic : t -> string -> unit

  val is_logic_set : t -> bool

  val get_logic : t -> string

  (** Set an option of the solver.

      Parameters: - The option to set
      - The value of the option *)
  val set_option : t -> string -> string -> unit

  (** Simplify a term or formula based on rewriting. *)
  val simplify : t -> Term.t -> Term.t

  (** Push (a) level(s) to the assertion stack.

      Parameters: - The number of levels to push *)
  val push : t -> int -> unit

  (** Pop (a) level(s) from the assertion stack.

      Parameters: - The number of levels to pop *)
  val pop : t -> int -> unit

  (** Reset all assertions. *)
  val reset : t -> unit

  (** Get the value of the given term in the current model.

      Parameters: - The term for which the value is queried *)
  val get_value : t -> Term.t -> Term.t

  (** Get the values of the given terms in the current model.

      Parameters: - The terms for which the values is queried *)
  val get_values : t -> Term.t array -> Term.t array

  (** Get the domain elements of uninterpreted sort s in the current model. The
      current model interprets s as the finite sort whose domain elements are
      given in the return value of this function.

      Parameters: - The uninterpreted sort in question *)
  val get_model_domain_elements : t -> Sort.t -> Term.t array

  (** Get the unsatisfiable core. *)
  val get_unsat_core : t -> Term.t array

  val get_assertions : t -> Term.t array

  val get_info : t -> string -> string

  val get_option : t -> string -> string

  val get_option_names : t -> string array

  val get_option_info : t -> string -> OptionInfo.t

  val get_unsat_assumptions : t -> Term.t array

  val get_unsat_core_lemmas : t -> Term.t array

  val get_difficulty : t -> (Term.t * Term.t) array

  val get_timeout_core : t -> Result.t * Term.t array

  val get_timeout_core_assuming :
    t -> Term.t array -> Result.t * Term.t array

  val get_proof : ?component:ProofComponent.t -> t -> Proof.t array

  val proof_to_string : ?format:ProofFormat.t -> t -> Proof.t -> string

  val get_learned_literals : ?kind:LearnedLitType.t -> t -> Term.t array

  (** Get the model.

      Parameters: - The list of uninterpreted sorts that should be printed in
      the model
      - The list of free constants that should be printed in the model *)
  val get_model : t -> Sort.t array -> Term.t array -> string

  (** Declare n-ary function symbol.

      Parameters: - The name of the function
      - The sorts of the parameters of this function
      - the sort of the return value of this function *)
  val declare_fun :
    t -> string -> Sort.t array -> Sort.t -> Term.t

  val declare_sort : ?fresh:bool -> t -> string -> int -> Sort.t

  val declare_datatype :
       t
    -> string
    -> DatatypeConstructorDecl.t array
    -> Sort.t

  (** Define n-ary function.

      Parameters: - The name of the function
      - The parameters of this function
      - The sort of the return value of this function
      - The function body *)
  val define_fun :
    t -> string -> Term.t array -> Sort.t -> Term.t -> Term.t

  val define_fun_rec :
       ?global:bool
    -> t
    -> string
    -> Term.t array
    -> Sort.t
    -> Term.t
    -> Term.t

  val define_fun_rec_term :
       ?global:bool
    -> t
    -> Term.t
    -> Term.t array
    -> Term.t
    -> Term.t

  val define_funs_rec :
       ?global:bool
    -> t
    -> Term.t array
    -> Term.t array array
    -> Term.t array
    -> unit

  val get_quantifier_elimination : t -> Term.t -> Term.t

  val get_quantifier_elimination_disjunct : t -> Term.t -> Term.t

  val declare_sep_heap : t -> Sort.t -> Sort.t -> unit

  val get_value_sep_heap : t -> Term.t

  val get_value_sep_nil : t -> Term.t

  val declare_pool :
    t -> string -> Sort.t -> Term.t array -> Term.t

  val block_model : ?mode:BlockModelsMode.t -> t -> unit

  val block_model_values : t -> Term.t array -> unit

  val get_instantiations : t -> string

  val get_interpolant :
    ?grammar:Grammar.t -> t -> Term.t -> Term.t

  val get_interpolant_next : t -> Term.t

  val get_abduct : ?grammar:Grammar.t -> t -> Term.t -> Term.t

  val get_abduct_next : t -> Term.t

  val mk_grammar :
    t -> Term.t array -> Term.t array -> Grammar.t

  val synth_fun :
       t
    -> TermManager.t
    -> string
    -> Term.t array
    -> Sort.t
    -> Grammar.t option
    -> Term.t

  val declare_sygus_var : t -> string -> Sort.t -> Term.t

  val add_sygus_constraint : t -> Term.t -> unit

  val get_sygus_constraints : t -> Term.t array

  val add_sygus_assume : t -> Term.t -> unit

  val get_sygus_assumptions : t -> Term.t array

  val add_sygus_inv_constraint :
    t -> Term.t -> Term.t -> Term.t -> Term.t -> unit

  val check_synth : t -> SynthResult.t

  val check_synth_next : t -> SynthResult.t

  val get_synth_solution : t -> Term.t -> Term.t

  val get_synth_solutions : t -> Term.t array -> Term.t array

  val find_synth :
    ?grammar:Grammar.t -> t -> FindSynthTarget.t -> Term.t

  val get_statistics : t -> Statistics.t
end
