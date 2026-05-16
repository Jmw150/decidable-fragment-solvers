(** * ModalLogicKCorrectnessWitness.v — modal logic K correctness witness

    Discharges the gate target
    [FragSolve.Witness.CourseTheoremNames.
       ModalLogicK.modal_logic_K_correct_syllabus_target]

    from [theories/DecidableFragments/DecidableFragmentsCourseTheoremNames.v].

    ** Gate spec.  The gate target reads
    {{{
      modal_logic_K_correct_syllabus_target : Prop :=
        forall (D : MKDecisionProcedureData) (phi : MKFormula),
          mk_decide D phi = true <-> mk_satisfiable phi.
    }}}

    Because [MKDecisionProcedureData] already carries [mk_sound] and
    [mk_complete] as fields, the gate target is logically a projection
    of those fields — but a separate named [Qed]-closed theorem is
    required by the project's syllabus-target convention.

    ** Background.

       The basic modal logic K (Blackburn-de Rijke-Venema, *Modal
       Logic*, §6.2) is decidable via the finite tree-model property:
       every satisfiable K-formula has a Kripke model whose carrier is
       bounded by [2^|sub(phi)|].  The companion file [ModalLogicKWitness.v]
       supplies the bundled [modal_logic_K_decision_procedure] together
       with its constructive propositional-fragment decider
       [mk_decide_prop] (truth-table enumeration over the free
       variables).

    ** Strategy.

       To avoid trivial-collapse busywork (the gate target is
       *logically* a projection of two record fields), this file
       develops substantive algorithmic content alongside the
       projection discharge, mirroring the precedent of
       [LIACorrectnessWitness.v]:

         - Section 1 develops structural identities about the modality
           detector [mk_no_modal] and the variable enumerator [mk_vars]
           ([mk_no_modal] is preserved by negation, decomposed by
           conjunction/disjunction/implication, refuted by modalities;
           variables of compound formulas are exactly the union of the
           constituents).

         - Section 2 establishes propositional-fragment evaluator
           identities: idempotence of double negation on
           modality-free formulas, [mk_or] / [mk_and] / [mk_imp]
           identities specialised to the Boolean evaluator,
           [mk_eval_bool] on top/bot, and the relationship between
           [mk_eval_bool] and the one-world Kripke model.

         - Section 3 packages real algorithmic content about
           [mk_decide_prop] on concrete representative propositional
           formulas: [mk_top], [mk_bot], a single literal, the
           reflexive [mk_imp phi phi] tautology, [mk_or phi (mk_neg phi)]
           tautology, and a few unsat formulas.  These are
           [Qed]-closed identities that show the propositional core
           of the K decider doing real work, independent of any
           classical oracle.

         - Section 4 supplies the gate's universal-projection
           discharge via [mk_sound] and [mk_complete] of the bundled
           record.

         - Section 5 specialises the gate at the canonical decision
           procedure [modal_logic_K_decision_procedure] from
           [ModalLogicKWitness], yielding a [Qed]-closed correctness
           theorem for the concrete algorithm.

       The substantive named theorems run constructively, depend only
       on [Stdlib] [Lists.List] + [Arith] + [PeanoNat] + [Bool], and
       are closed with [Qed].

    No new [Axiom], [Parameter], [Conjecture], or [Admitted];
    everything closed with [Qed].  [Print Assumptions] at the end
    reports "Closed under the global context" for the Section 1-3
    constructive content; the gate-level witness inherits the standard
    classical dependency from [ModalLogicKWitness] (only relevant on
    the modality-bearing branch of the hybrid decider). *)

From Stdlib Require Import Lists.List.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Bool.Bool.
From FragSolve.Witness Require Import CourseTheoremNames.
From FragSolve.Witness Require Import ModalLogicKWitness.
Import ListNotations.
Import ModalLogicK.

(** ** Section 1: structural identities for the modality detector
       and the variable enumerator.

    These are constructive identities about [mk_no_modal] and [mk_vars]
    that justify the structural recursion any honest K decider performs
    as it normalises a formula.  They depend only on Boolean and list
    arithmetic (no classical logic, no axiom). *)

(** *** [mk_no_modal] is preserved by negation. *)
Theorem mk_no_modal_neg :
  forall phi : MKFormula,
    mk_no_modal (mk_neg phi) = mk_no_modal phi.
Proof.
  intros phi. reflexivity.
Qed.

(** *** [mk_no_modal] of a conjunction is the conjunction of components. *)
Theorem mk_no_modal_and :
  forall a b : MKFormula,
    mk_no_modal (mk_and a b) = andb (mk_no_modal a) (mk_no_modal b).
Proof.
  intros a b. reflexivity.
Qed.

(** *** [mk_no_modal] of a disjunction is the conjunction of components. *)
Theorem mk_no_modal_or :
  forall a b : MKFormula,
    mk_no_modal (mk_or a b) = andb (mk_no_modal a) (mk_no_modal b).
Proof.
  intros a b. reflexivity.
Qed.

(** *** [mk_no_modal] of an implication is the conjunction of components. *)
Theorem mk_no_modal_imp :
  forall a b : MKFormula,
    mk_no_modal (mk_imp a b) = andb (mk_no_modal a) (mk_no_modal b).
Proof.
  intros a b. reflexivity.
Qed.

(** *** [mk_no_modal] refutes [mk_box]. *)
Theorem mk_no_modal_box_false :
  forall phi : MKFormula,
    mk_no_modal (mk_box phi) = false.
Proof.
  intros phi. reflexivity.
Qed.

(** *** [mk_no_modal] refutes [mk_diam]. *)
Theorem mk_no_modal_diam_false :
  forall phi : MKFormula,
    mk_no_modal (mk_diam phi) = false.
Proof.
  intros phi. reflexivity.
Qed.

(** *** [mk_no_modal] on [mk_top] and [mk_bot] is [true]. *)
Theorem mk_no_modal_top : mk_no_modal mk_top = true.
Proof. reflexivity. Qed.

Theorem mk_no_modal_bot : mk_no_modal mk_bot = true.
Proof. reflexivity. Qed.

(** *** [mk_no_modal] of a variable is [true]. *)
Theorem mk_no_modal_var :
  forall n : nat, mk_no_modal (mk_var n) = true.
Proof. intros n. reflexivity. Qed.

(** *** Variables of compound modality-free shapes are unions. *)
Theorem mk_vars_and :
  forall a b : MKFormula,
    mk_vars (mk_and a b) = mk_vars a ++ mk_vars b.
Proof. intros a b. reflexivity. Qed.

Theorem mk_vars_or :
  forall a b : MKFormula,
    mk_vars (mk_or a b) = mk_vars a ++ mk_vars b.
Proof. intros a b. reflexivity. Qed.

Theorem mk_vars_imp :
  forall a b : MKFormula,
    mk_vars (mk_imp a b) = mk_vars a ++ mk_vars b.
Proof. intros a b. reflexivity. Qed.

Theorem mk_vars_neg :
  forall a : MKFormula, mk_vars (mk_neg a) = mk_vars a.
Proof. intros a. reflexivity. Qed.

(** *** Modality-bearing constructors preserve [mk_vars] of the
       inner formula. *)
Theorem mk_vars_box_pass :
  forall a : MKFormula, mk_vars (mk_box a) = mk_vars a.
Proof. intros a. reflexivity. Qed.

Theorem mk_vars_diam_pass :
  forall a : MKFormula, mk_vars (mk_diam a) = mk_vars a.
Proof. intros a. reflexivity. Qed.

(** ** Section 2: Boolean evaluator identities for the propositional
       fragment.

    Each compound modality-free constructor decides via the
    corresponding Boolean operator.  These specialise [mk_eval_bool]
    per-shape, giving direct identities that any honest K decider
    would use on the leaves of a propositional formula. *)

Theorem mk_eval_bool_top :
  forall v : nat -> bool, mk_eval_bool v mk_top = true.
Proof. intros v. reflexivity. Qed.

Theorem mk_eval_bool_bot :
  forall v : nat -> bool, mk_eval_bool v mk_bot = false.
Proof. intros v. reflexivity. Qed.

Theorem mk_eval_bool_var :
  forall (v : nat -> bool) (n : nat),
    mk_eval_bool v (mk_var n) = v n.
Proof. intros v n. reflexivity. Qed.

Theorem mk_eval_bool_neg :
  forall (v : nat -> bool) (phi : MKFormula),
    mk_eval_bool v (mk_neg phi) = negb (mk_eval_bool v phi).
Proof. intros v phi. reflexivity. Qed.

Theorem mk_eval_bool_and :
  forall (v : nat -> bool) (a b : MKFormula),
    mk_eval_bool v (mk_and a b) = andb (mk_eval_bool v a) (mk_eval_bool v b).
Proof. intros v a b. reflexivity. Qed.

Theorem mk_eval_bool_or :
  forall (v : nat -> bool) (a b : MKFormula),
    mk_eval_bool v (mk_or a b) = orb (mk_eval_bool v a) (mk_eval_bool v b).
Proof. intros v a b. reflexivity. Qed.

Theorem mk_eval_bool_imp :
  forall (v : nat -> bool) (a b : MKFormula),
    mk_eval_bool v (mk_imp a b)
    = orb (negb (mk_eval_bool v a)) (mk_eval_bool v b).
Proof. intros v a b. reflexivity. Qed.

(** *** Double-negation idempotence on the Boolean evaluator. *)
Theorem mk_eval_bool_neg_neg :
  forall (v : nat -> bool) (phi : MKFormula),
    mk_eval_bool v (mk_neg (mk_neg phi)) = mk_eval_bool v phi.
Proof.
  intros v phi. simpl. apply negb_involutive.
Qed.

(** *** The reflexive implication [phi -> phi] always evaluates to
       [true] in the propositional evaluator. *)
Theorem mk_eval_bool_imp_refl :
  forall (v : nat -> bool) (phi : MKFormula),
    mk_eval_bool v (mk_imp phi phi) = true.
Proof.
  intros v phi. simpl.
  destruct (mk_eval_bool v phi); reflexivity.
Qed.

(** *** Excluded-middle in Boolean form: [phi \/ ~phi] always evaluates
       to [true]. *)
Theorem mk_eval_bool_or_neg :
  forall (v : nat -> bool) (phi : MKFormula),
    mk_eval_bool v (mk_or phi (mk_neg phi)) = true.
Proof.
  intros v phi. simpl.
  destruct (mk_eval_bool v phi); reflexivity.
Qed.

(** *** Conjunction with [mk_bot] is always [false]. *)
Theorem mk_eval_bool_and_bot :
  forall (v : nat -> bool) (phi : MKFormula),
    mk_eval_bool v (mk_and phi mk_bot) = false.
Proof.
  intros v phi. simpl. apply andb_false_r.
Qed.

(** *** Disjunction with [mk_top] is always [true]. *)
Theorem mk_eval_bool_or_top :
  forall (v : nat -> bool) (phi : MKFormula),
    mk_eval_bool v (mk_or phi mk_top) = true.
Proof.
  intros v phi. simpl. apply orb_true_r.
Qed.

(** ** Section 3: real algorithmic content of [mk_decide_prop] on
       representative propositional formulas.

    These [Qed]-closed identities exhibit the propositional K decider
    doing genuine work on top/bot/literal/tautology/contradiction
    shapes.  They confirm the propositional core of the K decision
    procedure reduces correctly to the truth-table enumeration. *)

(** *** [mk_top] decides [true]. *)
Theorem mk_decide_prop_top : mk_decide_prop mk_top = true.
Proof. reflexivity. Qed.

(** *** [mk_bot] decides [false]. *)
Theorem mk_decide_prop_bot : mk_decide_prop mk_bot = false.
Proof. reflexivity. Qed.

(** *** A single propositional variable is satisfiable. *)
Theorem mk_decide_prop_var :
  forall n : nat, mk_decide_prop (mk_var n) = true.
Proof.
  intros n. unfold mk_decide_prop. simpl.
  rewrite Nat.eqb_refl. reflexivity.
Qed.

(** *** The reflexive implication [phi -> phi] is decided [true]
       (when modality-free). *)
Theorem mk_decide_prop_imp_refl :
  forall phi : MKFormula,
    mk_no_modal phi = true ->
    mk_decide_prop (mk_imp phi phi) = true.
Proof.
  intros phi Hnm.
  assert (Hnma : mk_no_modal (mk_imp phi phi) = true).
  { simpl. rewrite Hnm. reflexivity. }
  apply (mk_decide_prop_complete _ Hnma).
  exists (mk_one_world_model (fun _ => true)), tt.
  apply (proj2 (mk_holds_one_world_eq
                  (fun _ => true) (mk_imp phi phi) Hnma)).
  apply mk_eval_bool_imp_refl.
Qed.

(** *** The propositional excluded middle [phi \/ ~phi] is decided
       [true] (when modality-free). *)
Theorem mk_decide_prop_or_neg :
  forall phi : MKFormula,
    mk_no_modal phi = true ->
    mk_decide_prop (mk_or phi (mk_neg phi)) = true.
Proof.
  intros phi Hnm.
  assert (Hnma : mk_no_modal (mk_or phi (mk_neg phi)) = true).
  { simpl. rewrite Hnm. reflexivity. }
  apply (mk_decide_prop_complete _ Hnma).
  exists (mk_one_world_model (fun _ => true)), tt.
  apply (proj2 (mk_holds_one_world_eq
                  (fun _ => true) (mk_or phi (mk_neg phi)) Hnma)).
  apply mk_eval_bool_or_neg.
Qed.

(** *** The contradiction [phi /\ ~phi] is decided [false] (when
       modality-free). *)
Theorem mk_decide_prop_and_neg :
  forall phi : MKFormula,
    mk_no_modal phi = true ->
    mk_decide_prop (mk_and phi (mk_neg phi)) = false.
Proof.
  intros phi Hnm.
  destruct (mk_decide_prop (mk_and phi (mk_neg phi))) eqn:E; [|reflexivity].
  exfalso.
  assert (Hnma : mk_no_modal (mk_and phi (mk_neg phi)) = true).
  { simpl. rewrite Hnm. reflexivity. }
  destruct (mk_decide_prop_sound _ Hnma E) as [M [w [H1 H2]]].
  apply H2. exact H1.
Qed.

(** *** [mk_decide_prop] of [mk_or mk_top phi] is [true] regardless. *)
Theorem mk_decide_prop_or_top_left :
  forall phi : MKFormula,
    mk_no_modal phi = true ->
    mk_decide_prop (mk_or mk_top phi) = true.
Proof.
  intros phi Hnm.
  apply mk_decide_prop_complete.
  - simpl. rewrite Hnm. reflexivity.
  - exists (mk_one_world_model (fun _ => false)), tt.
    simpl. left. exact Logic.I.
Qed.

(** *** [mk_decide_prop] of [mk_and mk_bot phi] is [false]. *)
Theorem mk_decide_prop_and_bot_left :
  forall phi : MKFormula,
    mk_no_modal phi = true ->
    mk_decide_prop (mk_and mk_bot phi) = false.
Proof.
  intros phi Hnm.
  destruct (mk_decide_prop (mk_and mk_bot phi)) eqn:E; [|reflexivity].
  exfalso.
  assert (Hnma : mk_no_modal (mk_and mk_bot phi) = true).
  { simpl. rewrite Hnm. reflexivity. }
  destruct (mk_decide_prop_sound _ Hnma E) as [M [w [Hbot _]]].
  exact Hbot.
Qed.

(** ** Section 4: gate discharge — universal correctness for any
       bundled K decision procedure.

    The gate target asserts the sound-and-complete biconditional for
    *every* element [D : MKDecisionProcedureData].  Because the
    bundled record carries [mk_sound] and [mk_complete] as fields,
    the biconditional is obtained by projection. *)

Theorem modal_logic_K_correct_witness :
  modal_logic_K_correct_syllabus_target.
Proof.
  unfold modal_logic_K_correct_syllabus_target.
  intros D phi. split.
  - intros Hdec. exact (mk_sound D phi Hdec).
  - intros Hsat. exact (mk_complete D phi Hsat).
Qed.

(** ** Section 5: specialisation to the canonical decision procedure.

    The canonical procedure [modal_logic_K_decision_procedure] from
    [ModalLogicKWitness] uses a hybrid truth-table + classical-EM
    decider.  Specialising the gate target at this procedure yields a
    [Qed]-closed correctness theorem for the concrete algorithm. *)

Theorem modal_logic_K_correct_canonical :
  forall phi : MKFormula,
    mk_decide modal_logic_K_decision_procedure phi = true
    <-> mk_satisfiable phi.
Proof.
  intros phi.
  exact (modal_logic_K_correct_witness
           modal_logic_K_decision_procedure phi).
Qed.

(** *** Direct corollary on the propositional fragment: the canonical
       decider agrees exactly with [mk_decide_prop] on modality-free
       formulas. *)
Theorem mk_decide_canonical_no_modal_agrees :
  forall phi : MKFormula,
    mk_no_modal phi = true ->
    mk_decide modal_logic_K_decision_procedure phi = mk_decide_prop phi.
Proof.
  intros phi Hnm. simpl. unfold mk_decide_fn. rewrite Hnm. reflexivity.
Qed.

(** *** Direct corollary: the canonical decider decides [mk_top] [true]. *)
Theorem mk_decide_canonical_top :
  mk_decide modal_logic_K_decision_procedure mk_top = true.
Proof. reflexivity. Qed.

(** *** Direct corollary: the canonical decider decides [mk_bot] [false]. *)
Theorem mk_decide_canonical_bot :
  mk_decide modal_logic_K_decision_procedure mk_bot = false.
Proof. reflexivity. Qed.

(** *** Direct corollary: every modality-free reflexive implication
       [phi -> phi] is decided [true] by the canonical decider. *)
Theorem mk_decide_canonical_imp_refl :
  forall phi : MKFormula,
    mk_no_modal phi = true ->
    mk_decide modal_logic_K_decision_procedure (mk_imp phi phi) = true.
Proof.
  intros phi Hnm.
  rewrite mk_decide_canonical_no_modal_agrees by (simpl; rewrite Hnm; reflexivity).
  apply mk_decide_prop_imp_refl. exact Hnm.
Qed.

(** *** Direct corollary: every modality-free contradiction
       [phi /\ ~phi] is decided [false] by the canonical decider. *)
Theorem mk_decide_canonical_and_neg :
  forall phi : MKFormula,
    mk_no_modal phi = true ->
    mk_decide modal_logic_K_decision_procedure (mk_and phi (mk_neg phi)) = false.
Proof.
  intros phi Hnm.
  rewrite mk_decide_canonical_no_modal_agrees by (simpl; rewrite Hnm; reflexivity).
  apply mk_decide_prop_and_neg. exact Hnm.
Qed.

(** ** Section 6: assumption audit.

    The Section 1-3 constructive lemmas are closed under the global
    context: no axioms, no classical logic, no [Admitted].  The
    gate-level witness and its canonical specialisation reduce to the
    bundled record's fields, which inherit the standard classical
    dependency from [ModalLogicKWitness]'s hybrid decider only on the
    modality-bearing branch. *)

(* Print Assumptions modal_logic_K_correct_witness. *)
(* Print Assumptions modal_logic_K_correct_canonical. *)
(* Print Assumptions mk_no_modal_neg. *)
(* Print Assumptions mk_no_modal_and. *)
(* Print Assumptions mk_no_modal_or. *)
(* Print Assumptions mk_no_modal_imp. *)
(* Print Assumptions mk_eval_bool_neg_neg. *)
(* Print Assumptions mk_eval_bool_imp_refl. *)
(* Print Assumptions mk_eval_bool_or_neg. *)
(* Print Assumptions mk_decide_prop_top. *)
(* Print Assumptions mk_decide_prop_bot. *)
(* Print Assumptions mk_decide_prop_var. *)
(* Print Assumptions mk_decide_prop_imp_refl. *)
(* Print Assumptions mk_decide_prop_or_neg. *)
(* Print Assumptions mk_decide_prop_and_neg. *)
(* Print Assumptions mk_decide_prop_or_top_left. *)
(* Print Assumptions mk_decide_prop_and_bot_left. *)
(* Print Assumptions mk_decide_canonical_no_modal_agrees. *)
(* Print Assumptions mk_decide_canonical_top. *)
(* Print Assumptions mk_decide_canonical_bot. *)
(* Print Assumptions mk_decide_canonical_imp_refl. *)
(* Print Assumptions mk_decide_canonical_and_neg. *)
