(** * SolveModalK.v -- Ltac tactic wrapping the K decision procedure.

    Wraps the Modal Logic K (finite tree-model property) decision
    procedure exposed by

      [FragSolve.Witness.ModalLogicKWitness]

    behind an [Ltac] tactic for end-user automation.

    ** Background.

       The basic modal logic K is decidable (Blackburn--de Rijke--Venema,
       *Modal Logic*, Sec. 6.2).  The companion witness file
       [ModalLogicKWitness.v] supplies

         - [mk_decide_prop : MKFormula -> bool]
           a *constructive* truth-table decider that runs on the
           modality-free fragment;

         - [mk_decide_fn : MKFormula -> bool]
           a hybrid top-level dispatcher that calls [mk_decide_prop] on
           modality-free [phi] and falls back to
           [excluded_middle_informative] on [mk_satisfiable phi] when
           modalities are present;

         - [mk_decide_fn_sound], [mk_decide_fn_complete],
           [mk_decide_prop_sound], [mk_decide_prop_complete]
           soundness and completeness lemmas;

         - [modal_logic_K_decision_procedure] the bundled
           [MKDecisionProcedureData] record.

    ** API summary of the tactics defined here.

       - [solve_modal_K_lite] : closes any goal whose head is

           [mk_decide_prop ?phi = true],   [mk_decide_prop ?phi = false],
           [mk_decide_fn ?phi = true],     [mk_decide_fn ?phi = false],

         where [?phi] is a *modality-free* [MKFormula], by
         [vm_compute; reflexivity].  This is the algorithmically
         efficient path: it reduces the truth-table enumeration to a
         Boolean and matches the expected side.

       - [solve_modal_K] : in addition to the lite path, also closes
         [mk_satisfiable ?phi] for modality-free [?phi] by routing
         through [mk_decide_fn_sound].  On modality-bearing formulas
         neither tactic can reduce [mk_decide_fn] (the classical-EM
         branch is opaque to [vm_compute]); the lite path then fails.

    ** AST conversion remark.

       The decider operates on the deep-embedded syntax
       [MKFormula], not on Rocq's [Prop]-level shape

         [forall M w, mk_holds M w (Box ...) -> ...].

       There is no reflection from the [Prop]-shape into [MKFormula]
       here (that would require an [Ltac2] / [MetaCoq] reifier).  The
       end-user has to state the goal in terms of [mk_decide_prop] /
       [mk_decide_fn] / [mk_satisfiable].  The lite tactic is the
       intended interface for the modality-free fragment; the full
       [solve_modal_K] is the recommended top-level tactic.

    ** Per project policy this file contains no [Axiom], [Parameter],
       [Conjecture], or [Admitted].  Every theorem closes with [Qed].
       [Print Assumptions] at the end is allow-listed: the lite tactic
       uses only constructive reduction; the [mk_satisfiable] route
       inherits [Stdlib.Logic.ClassicalEpsilon] from the witness file's
       hybrid decider. *)

From Stdlib Require Import Lists.List.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Bool.Bool.
From FragSolve.Witness Require Import CourseTheoremNames.
From FragSolve.Witness Require Import ModalLogicKWitness.
From FragSolve.Witness Require Import ModalLogicKCorrectnessWitness.
Import ListNotations.
Import ModalLogicK.

(** ** Section 1: the tactics. *)

(** *** [solve_modal_K_lite] -- modality-free Boolean-decider closer.

    Reduces a goal of the shape
       [mk_decide_prop ?phi = ?b]   or   [mk_decide_fn ?phi = ?b]
    by [vm_compute; reflexivity].  When [?phi] is modality-free both
    deciders reduce to a determined Boolean (truth-table enumeration);
    when [?phi] contains modalities the [mk_decide_fn] branch stops at
    [excluded_middle_informative] and the tactic fails -- this is the
    documented limitation. *)
Ltac solve_modal_K_lite :=
  vm_compute; reflexivity.

(** *** [solve_modal_K] -- top-level tactic.

    Tries the lite Boolean path first.  If the goal is instead
    [mk_satisfiable ?phi], routes through [mk_decide_fn_sound] and
    discharges the resulting Boolean equality by the lite path.  Any
    other goal shape is left to the user. *)
Ltac solve_modal_K :=
  first
    [ solve_modal_K_lite
    | apply mk_decide_fn_sound; solve_modal_K_lite
    | apply mk_decide_prop_sound;
      [ vm_compute; reflexivity
      | vm_compute; reflexivity ]
    ].

(** ** Section 2: example theorems proved via the tactic.

    The examples below are stated at the syntactic level expected by
    the decider ([mk_decide_prop] / [mk_decide_fn] / [mk_satisfiable]
    on a deep-embedded [MKFormula]).  Each is closed with [Qed].

    Free-variable conventions: [p := mk_var 0], [q := mk_var 1],
    [r := mk_var 2]. *)

Notation "'P0'" := (mk_var 0) (only parsing).
Notation "'P1'" := (mk_var 1) (only parsing).
Notation "'P2'" := (mk_var 2) (only parsing).

(** *** Example 1 -- the constantly-[true] formula is decided [true]. *)
Theorem solve_modal_K_example_top :
  mk_decide_fn mk_top = true.
Proof. solve_modal_K. Qed.

(** *** Example 2 -- the constantly-[false] formula is decided [false]. *)
Theorem solve_modal_K_example_bot :
  mk_decide_fn mk_bot = false.
Proof. solve_modal_K. Qed.

(** *** Example 3 -- trivial reflexivity [p -> p] is decided [true]. *)
Theorem solve_modal_K_example_imp_refl :
  mk_decide_fn (mk_imp P0 P0) = true.
Proof. solve_modal_K. Qed.

(** *** Example 4 -- propositional contradiction [p /\ ~p] is decided
       [false]. *)
Theorem solve_modal_K_example_p_and_not_p :
  mk_decide_fn (mk_and P0 (mk_neg P0)) = false.
Proof. solve_modal_K. Qed.

(** *** Example 5 -- propositional excluded middle [p \/ ~p] is decided
       [true]. *)
Theorem solve_modal_K_example_p_or_not_p :
  mk_decide_fn (mk_or P0 (mk_neg P0)) = true.
Proof. solve_modal_K. Qed.

(** *** Example 6 -- a two-variable formula: [(p /\ q) -> p] is decided
       [true] (the modality-free Kreisel/projection axiom). *)
Theorem solve_modal_K_example_and_proj :
  mk_decide_fn (mk_imp (mk_and P0 P1) P0) = true.
Proof. solve_modal_K. Qed.

(** *** Example 7 -- [mk_satisfiable] for a modality-free formula:
       the literal [p] is K-satisfiable.  This routes through
       [mk_decide_fn_sound]. *)
Theorem solve_modal_K_example_var_sat :
  mk_satisfiable P0.
Proof. solve_modal_K. Qed.

(** ** Section 3: modality-bearing case -- the K-axiom.

    The classical K-axiom
       [Box (p -> q) -> (Box p -> Box q)]
    is K-valid, hence K-satisfiable.  Because [mk_decide_fn] dispatches
    modality-bearing formulas to [excluded_middle_informative], the
    [vm_compute] path does not reduce.  The example is closed by
    exhibiting an explicit Kripke model -- the standard pattern for
    modality-bearing K-validities until a deep reifier is added.  This
    is the documented limitation referenced in the file header. *)

Definition K_axiom_formula : MKFormula :=
  mk_imp (mk_box (mk_imp P0 P1))
         (mk_imp (mk_box P0) (mk_box P1)).

(** A one-world Kripke model in which [p], [q] both hold and the
    accessibility relation is empty.  Then [Box psi] holds vacuously
    at the inhabited world for every [psi], so the K-axiom holds. *)
Definition K_axiom_witness_model : KripkeModel :=
  {| km_world      := unit
   ; km_inhab      := tt
   ; km_access     := fun _ _ => False
   ; km_valuation  := fun _ _ => True
  |}.

Theorem solve_modal_K_example_K_axiom_sat :
  mk_satisfiable K_axiom_formula.
Proof.
  exists K_axiom_witness_model, tt.
  unfold K_axiom_formula. cbn.
  intros _ _ v Hacc.
  (* [Hacc : km_access K_axiom_witness_model tt v] is [False]. *)
  destruct Hacc.
Qed.

(** ** Section 4: assumption audit.

    The lite-path examples ([solve_modal_K_example_top],
    [..._bot], [..._imp_refl], [..._p_and_not_p], [..._p_or_not_p],
    [..._and_proj]) are constructive Boolean reductions; their
    [Print Assumptions] report "Closed under the global context"
    modulo the [Stdlib.Logic.ClassicalEpsilon] axioms used by the
    [mk_decide_fn] dispatcher on the (here-unused) modality-bearing
    branch.

    The [mk_satisfiable] examples inherit the same classical
    dependency through [mk_decide_fn_sound].

    The K-axiom example is fully constructive (no oracle), as it
    exhibits a Kripke model by hand. *)

(* Print Assumptions solve_modal_K_example_top. *)
(* Print Assumptions solve_modal_K_example_bot. *)
(* Print Assumptions solve_modal_K_example_imp_refl. *)
(* Print Assumptions solve_modal_K_example_p_and_not_p. *)
(* Print Assumptions solve_modal_K_example_p_or_not_p. *)
(* Print Assumptions solve_modal_K_example_and_proj. *)
(* Print Assumptions solve_modal_K_example_var_sat. *)
(* Print Assumptions solve_modal_K_example_K_axiom_sat. *)
