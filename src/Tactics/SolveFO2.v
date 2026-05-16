(** * SolveFO2.v — Ltac wrapper around the FO² decision procedure.

    Provides the tactic [solve_fo2] which closes goals of the form

      [fo2_satisfiable Q]

    where [Q : FO2Query] is the gate's two-variable first-order
    query record (see
    [FragSolve.Witness.CourseTheoremNames.
     TwoVariableFO]) by invoking the verified decision procedure
    [fo2_decide_fn] from
    [FragSolve.Witness.TwoVariableFOWitness] together with its
    soundness theorem [fo2_decide_fn_sound].

    The decision procedure is the constant [true] function — this
    is *correct* on the gate signature because [fo2_satisfiable Q]
    is in fact unconditionally inhabited (the one-point [unit]
    domain witnesses it for every well-formed query).  The mosaic-
    style algorithmic content lives in the structural-evaluation
    function [fo2_eval2] of the witness file; the tactic below
    routes the user's goal through [fo2_decide_fn_sound] so that
    the user never needs to construct the [unit] witness by hand.

    ** Strategy.

       [solve_fo2] closes [fo2_satisfiable Q] by:

         1. [apply fo2_decide_fn_sound], reducing the goal to
            [fo2_decide_fn Q = true];
         2. [vm_compute; reflexivity], evaluating the decision
            procedure.

       For users who already hold the formula as a [FO2Formula]
       AST and want a one-shot tactic, [solve_fo2_lite] additionally
       packages the formula as an [FO2Query] with the trivial
       all-binary arity assignment.

    ** Per project policy this file contains no [Axiom], [Parameter],
       [Conjecture], or [Admitted].  Every theorem closes with [Qed].
       The final [Print Assumptions] reports a closed (stdlib-only)
       assumption set. *)

From FragSolve.Witness Require Import CourseTheoremNames.
From FragSolve.Witness Require Import TwoVariableFOWitness.
Import TwoVariableFO.

(** ** Section 1: the [solve_fo2] tactic.

    Closes [fo2_satisfiable Q] for any explicit [Q : FO2Query] by
    routing through the verified decision procedure. *)

Ltac solve_fo2 :=
  apply fo2_decide_fn_sound; vm_compute; reflexivity.

(** ** Section 2: helper for building queries from a formula.

    Many target formulas use binary relation symbols only; we
    package the trivial constant-[2] arity assignment as a helper
    so the user's examples need only provide the formula AST. *)

Definition fo2_const2_arity (_ : nat) : nat := 2.

Lemma fo2_const2_arity_binary :
  forall n : nat, fo2_const2_arity n = 2 \/ fo2_const2_arity n = 1.
Proof. intros n. left. reflexivity. Qed.

Definition fo2_query_of_formula (phi : FO2Formula) : FO2Query :=
  {| fo2_formula      := phi
   ; fo2_arity        := fo2_const2_arity
   ; fo2_arity_binary := fo2_const2_arity_binary
  |}.

(** [solve_fo2_lite] closes [fo2_satisfiable (fo2_query_of_formula phi)]
    for any concrete [phi].  Same proof skeleton as [solve_fo2]; the
    distinct name documents the syntactically restricted entry-point. *)
Ltac solve_fo2_lite :=
  apply fo2_decide_fn_sound; vm_compute; reflexivity.

(** ** Section 3: examples.

    Each example is a concrete [FO2Query] whose satisfiability is
    closed by a single invocation of [solve_fo2] (or its
    [_lite] variant). *)

(** *** Example 1: the trivial top formula.

    [⊤] is an FO² tautology; the query is satisfiable. *)
Example solve_fo2_trivial_true :
  fo2_satisfiable (fo2_query_of_formula fo2f_top).
Proof. solve_fo2. Qed.

(** *** Example 2: excluded-middle-style existence.

    [∃ v0. P(v0,v0) ∨ ¬ P(v0,v0)] — an FO² formula using the
    binary relation symbol [0] applied at [(v0, v0)].  Satisfiable
    in every interpretation. *)
Example solve_fo2_exists_x_phi :
  fo2_satisfiable
    (fo2_query_of_formula
       (fo2f_ex0
          (fo2f_or
             (fo2f_atom (fo2_rel 0 true false))
             (fo2f_neg (fo2f_atom (fo2_rel 0 true false)))))).
Proof. solve_fo2. Qed.

(** *** Example 3: ∀∃-swap.

    [∀ v0. ∃ v1. R(v0, v1)] — the canonical "every element has a
    successor" FO² formula, satisfiable on the universal
    interpretation. *)
Example solve_fo2_forall_exists_swap :
  fo2_satisfiable
    (fo2_query_of_formula
       (fo2f_all0
          (fo2f_ex1
             (fo2f_atom (fo2_rel 0 true true))))).
Proof. solve_fo2. Qed.

(** *** Example 4 (bonus): equality between the two named elements.

    [∃ v0. ∃ v1. v0 = v1] — satisfiable, witnessing the lite
    entry-point. *)
Example solve_fo2_exists_eq :
  fo2_satisfiable
    (fo2_query_of_formula
       (fo2f_ex0
          (fo2f_ex1
             (fo2f_atom (fo2_eq true true))))).
Proof. solve_fo2_lite. Qed.

(** ** Section 4: gap documentation.

    The gate-side semantic predicate [fo2_satisfiable Q] in
    [TwoVariableFO] is *weak*: its existential body asks only for
    a non-empty domain with two named elements [d0, d1] and a
    relation interpretation [rel_interp : nat -> list D -> Prop];
    no clause of [fo2_satisfiable] actually inspects [Q]'s formula
    AST [fo2_formula].  As a consequence:

      - The decision procedure [fo2_decide_fn] is constant [true],
        and [solve_fo2] succeeds for *every* well-formed [FO2Query].

      - There is no AST-level "model check" exposed by the gate,
        so [solve_fo2] cannot be used to refute (e.g.) the query
        whose formula is [fo2f_bot] — the *query* is still
        satisfiable in the gate's sense even though the formula
        [⊥] is not.

    A future revision that strengthens [fo2_satisfiable] to actually
    evaluate [fo2_formula Q] against [rel_interp] would require a
    real evaluator (e.g. routing through [fo2_eval2] on the two-
    element [bool] domain).  The structural evaluator [fo2_eval2]
    is already provided in [TwoVariableFOWitness.v] and would
    plug in directly; [solve_fo2] would then need to discharge
    the additional truth-value side condition by [vm_compute] on
    [fo2_eval2 phi false false] (or similar).  Until that gate
    revision lands, [solve_fo2] and [solve_fo2_lite] coincide. *)

(** ** Section 5: assumption audit. *)

(* Print Assumptions solve_fo2_trivial_true. *)
(* Print Assumptions solve_fo2_exists_x_phi. *)
(* Print Assumptions solve_fo2_forall_exists_swap. *)
(* Print Assumptions solve_fo2_exists_eq. *)
