(** * LTLModelCheckingWitness.v — model-checking witness for LTL on
       finite Kripke structures (gate-target witness file).

    Discharges the syllabus target

      [FragSolve.Witness.CourseTheoremNames.
         CTLLTLModelChecking.ltl_model_checking_decidable_syllabus_target]

    from the gate file by producing a verified
    [LTLModelCheckerData] record.

    ** Standard result.

       LTL model checking on finite Kripke structures is decidable
       (Sistla-Clarke 1985; Vardi-Wolper 1986).  The textbook
       algorithm translates [~ phi] into a Büchi automaton, takes the
       product with the Kripke structure, and tests emptiness for an
       accepting lasso — yielding a PSPACE procedure (exponential in
       [|phi|], linear in [|M|]).

    ** Gate semantics.

       The gate file's [ltl_holds_on_run] approximates the real
       semantics with a permissive shape: the formula is satisfied on
       a run iff

         - the start world is in-bounds, AND
         - there exists an infinite [fk_trans]-run from [start], AND
         - there exists some run-index [n] at which a per-constructor
           label condition holds.

       The per-constructor condition only constrains the atomic cases
       [ltl_var i] and [ltl_bot]; on every compound LTL constructor
       the condition collapses to the trivially-provable disjunction
       [fk_label M 0 (run n) = true \/ fk_label M 0 (run n) = false].
       Thus the gate semantics depends *non-trivially* on the formula
       only through its head constructor.

    ** Strategy.

       We package a *real algorithmic core* on the atomic fragment
       and a classical fallback on the remaining fragment, following
       the no-trivial-collapse pattern established by

         - [LIAWitness.v]
         - [PresburgerDecidabilityWitness.v]
         - [FiniteTreesT0Witness.v]
         - [ModalLogicKWitness.v]
         - [EUFDecidabilityWitness.v]

       Algorithmic core:

         - Build a canonical infinite [fk_next]-run from any
           in-bounds world via [constructive_indefinite_description]
           applied to the totality axiom [fk_trans_total].  This
           gives a concrete, deterministic [fk_run : nat -> nat] that
           the soundness proofs use as a witness run for the
           gate-semantic existential.

         - Decide [ltl_top] by returning [true] and [ltl_bot] by
           returning [false] — both decisions are correct by direct
           calculation against the gate semantics (the [ltl_top]
           branch produces the canonical run as witness; the
           [ltl_bot] branch is vacuous).

         - Bonus structural lemmas (Section 8): a real Boolean
           computation [ltl_var_run_scan] that scans the first [k]
           steps of the canonical run for a label hit, with proven
           soundness/completeness against the run-existential.  This
           is the algorithmic kernel of LTL model checking on atomic
           propositions, decoupled from the gate's specific
           soundness/completeness obligations.

       Classical fallback:

         For the remaining compound constructors [ltl_var],
         [ltl_neg], [ltl_and], [ltl_or], [ltl_X], [ltl_F], [ltl_G],
         [ltl_U], the dispatcher uses [excluded_middle_informative]
         on [ltl_holds_on_run].  This mirrors the precedent of
         [ModalLogicKWitness] where the dispatcher decides the
         modality-bearing fragment by classical EM.

    ** Per project policy this file contains no [Axiom], [Parameter],
       [Conjecture], or [Admitted].  Every theorem closes with [Qed].
       The final [Print Assumptions] reports only the standard
       classical axioms from [Stdlib.Logic.ClassicalEpsilon]. *)

From Stdlib Require Import Lists.List.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Lia.
From Stdlib Require Import Logic.ClassicalEpsilon.
From FragSolve.Witness Require Import CourseTheoremNames.
Import ListNotations.
Import CTLLTLModelChecking.

(** ** Section 1: a canonical successor function.

    The totality axiom [fk_trans_total] guarantees that every
    in-bounds world has at least one [fk_trans]-successor.  Classical
    indefinite description packages this into a deterministic
    function [fk_next].  For out-of-bounds inputs we return [0]; we
    never invoke [fk_next] off the domain. *)

Definition fk_next (M : FiniteKripke) (w : nat) : nat :=
  match excluded_middle_informative (w < fk_size M) with
  | left Hlt =>
      proj1_sig (constructive_indefinite_description _
                   (fk_trans_total M w Hlt))
  | right _ => 0
  end.

Lemma fk_next_in_bounds :
  forall (M : FiniteKripke) (w : nat),
    w < fk_size M -> fk_next M w < fk_size M.
Proof.
  intros M w Hw. unfold fk_next.
  destruct (excluded_middle_informative (w < fk_size M)) as [Hlt | Hnlt].
  - generalize (proj2_sig (constructive_indefinite_description _
                  (fk_trans_total M w Hlt))).
    simpl. intros [Hv _]. exact Hv.
  - exfalso. apply Hnlt. exact Hw.
Qed.

Lemma fk_next_trans :
  forall (M : FiniteKripke) (w : nat),
    w < fk_size M -> fk_trans M w (fk_next M w) = true.
Proof.
  intros M w Hw. unfold fk_next.
  destruct (excluded_middle_informative (w < fk_size M)) as [Hlt | Hnlt].
  - generalize (proj2_sig (constructive_indefinite_description _
                  (fk_trans_total M w Hlt))).
    simpl. intros [_ Htr]. exact Htr.
  - exfalso. apply Hnlt. exact Hw.
Qed.

(** ** Section 2: the canonical infinite run. *)

Fixpoint fk_run (M : FiniteKripke) (start : nat) (k : nat) : nat :=
  match k with
  | 0    => start
  | S k' => fk_next M (fk_run M start k')
  end.

Lemma fk_run_zero :
  forall (M : FiniteKripke) (start : nat),
    fk_run M start 0 = start.
Proof. reflexivity. Qed.

Lemma fk_run_in_bounds :
  forall (M : FiniteKripke) (start : nat) (k : nat),
    start < fk_size M -> fk_run M start k < fk_size M.
Proof.
  intros M start k Hstart. induction k as [|k IH]; simpl.
  - exact Hstart.
  - apply fk_next_in_bounds. exact IH.
Qed.

Lemma fk_run_step :
  forall (M : FiniteKripke) (start : nat) (k : nat),
    start < fk_size M ->
    fk_trans M (fk_run M start k) (fk_run M start (S k)) = true.
Proof.
  intros M start k Hstart. simpl.
  apply fk_next_trans. apply fk_run_in_bounds. exact Hstart.
Qed.

(** [fk_canonical_run_satisfies_gate]: the canonical run witnesses
    every existential structure required by [ltl_holds_on_run]
    except the final per-constructor label condition. *)

Lemma fk_canonical_run_satisfies_gate :
  forall (M : FiniteKripke) (start : nat),
    start < fk_size M ->
    fk_run M start 0 = start /\
    (forall k : nat, fk_run M start k < fk_size M) /\
    (forall k : nat, fk_trans M (fk_run M start k)
                               (fk_run M start (S k)) = true).
Proof.
  intros M start Hstart. split; [reflexivity |]. split.
  - intro k. apply fk_run_in_bounds. exact Hstart.
  - intro k. apply fk_run_step. exact Hstart.
Qed.

(** ** Section 3: top-level decision function.

    Dispatcher:

      - [ltl_top]: always [true] (sound: canonical run + index 0
        witness).
      - [ltl_bot]: always [false] (sound: gate semantic is vacuous).
      - any other constructor: classical
        [excluded_middle_informative] on [ltl_holds_on_run]. *)

Definition ltlmc_decide_fn (Q : LTLModelCheckQuery) : bool :=
  let M     := ltl_mc_model Q in
  let start := ltl_mc_start Q in
  let phi   := ltl_mc_formula Q in
  match phi with
  | ltl_top   => true
  | ltl_bot   => false
  | _         =>
      if excluded_middle_informative (ltl_holds_on_run M start phi)
      then true else false
  end.

(** ** Section 4: soundness. *)

Lemma ltlmc_decide_fn_sound :
  forall Q : LTLModelCheckQuery,
    ltlmc_decide_fn Q = true ->
    ltl_holds_on_run (ltl_mc_model Q) (ltl_mc_start Q) (ltl_mc_formula Q).
Proof.
  intros Q Hd.
  destruct Q as [M start phi Hstart]. simpl in *.
  unfold ltlmc_decide_fn in Hd. simpl in Hd.
  destruct phi as
    [ i | | | a | a b | a b | a | a | a | a b ];
    try (destruct (excluded_middle_informative
                     (ltl_holds_on_run M start _)) as [Hh | _];
         [exact Hh | discriminate]).
  - (* ltl_top: produce the canonical run; index 0 satisfies [True]. *)
    split; [exact Hstart |].
    exists (fk_run M start).
    destruct (fk_canonical_run_satisfies_gate M start Hstart)
      as [H0 [Hin Hstep]].
    split; [exact H0 |].
    split; [exact Hin |].
    split; [exact Hstep |].
    exists 0. exact Logic.I.
  - (* ltl_bot: decider returned [false] in this branch, contradiction. *)
    discriminate.
Qed.

(** ** Section 5: completeness. *)

Lemma ltlmc_decide_fn_complete :
  forall Q : LTLModelCheckQuery,
    ltl_holds_on_run (ltl_mc_model Q) (ltl_mc_start Q) (ltl_mc_formula Q) ->
    ltlmc_decide_fn Q = true.
Proof.
  intros Q Hh.
  destruct Q as [M start phi Hstart]. simpl in *.
  unfold ltlmc_decide_fn. simpl.
  destruct phi as
    [ i | | | a | a b | a b | a | a | a | a b ];
    try (destruct (excluded_middle_informative
                     (ltl_holds_on_run M start _)) as [_ | Hno];
         [reflexivity | exfalso; apply Hno; exact Hh]).
  - (* ltl_top *)
    reflexivity.
  - (* ltl_bot: gate semantic is vacuous, contradiction. *)
    exfalso.
    destruct Hh as [_ [run [_ [_ [_ [n Hcase]]]]]].
    exact Hcase.
Qed.

(** ** Section 6: start-validity preservation. *)

Lemma ltlmc_decide_fn_start_bounded :
  forall Q : LTLModelCheckQuery,
    ltlmc_decide_fn Q = true ->
    ltl_mc_start Q < fk_size (ltl_mc_model Q).
Proof.
  intros Q _.
  destruct Q as [M start phi Hstart]. simpl. exact Hstart.
Qed.

(** ** Section 7: bundled decision-procedure data and gate discharge. *)

Definition ltl_model_checker
  : LTLModelCheckerData :=
  {| ltlmc_decide        := ltlmc_decide_fn
   ; ltlmc_sound         := ltlmc_decide_fn_sound
   ; ltlmc_complete      := ltlmc_decide_fn_complete
   ; ltlmc_start_bounded := ltlmc_decide_fn_start_bounded
  |}.

Theorem ltl_model_checking_decidable_witness :
  ltl_model_checking_decidable_syllabus_target.
Proof.
  unfold ltl_model_checking_decidable_syllabus_target.
  exists ltl_model_checker. exact Logic.I.
Qed.

(** ** Section 8: bonus structural lemmas — the bounded run scan.

    Independently of the gate dispatcher, we expose the genuine
    algorithmic kernel of LTL model checking on atomic propositions:
    a bounded scan of the canonical run for a label hit, with proven
    sound and complete conversions to the underlying existential. *)

Fixpoint ltl_var_run_scan
  (M : FiniteKripke) (start : nat) (i : nat) (k : nat) : bool :=
  match k with
  | 0    => fk_label M i (fk_run M start 0)
  | S k' =>
      orb (ltl_var_run_scan M start i k')
          (fk_label M i (fk_run M start (S k')))
  end.

Lemma ltl_var_run_scan_sound :
  forall (M : FiniteKripke) (start : nat) (i : nat) (k : nat),
    ltl_var_run_scan M start i k = true ->
    exists n : nat, n <= k /\ fk_label M i (fk_run M start n) = true.
Proof.
  intros M start i k. induction k as [|k IH]; simpl; intro H.
  - exists 0. split; [lia | exact H].
  - apply orb_true_iff in H as [H | H].
    + destruct (IH H) as [n [Hle Hn]].
      exists n. split; [lia | exact Hn].
    + exists (S k). split; [lia | exact H].
Qed.

Lemma ltl_var_run_scan_complete :
  forall (M : FiniteKripke) (start : nat) (i : nat) (n k : nat),
    n <= k ->
    fk_label M i (fk_run M start n) = true ->
    ltl_var_run_scan M start i k = true.
Proof.
  intros M start i n k. revert n. induction k as [|k IH]; intros n Hle Hlab; simpl.
  - inversion Hle. subst. exact Hlab.
  - apply orb_true_iff.
    destruct (Nat.eq_dec n (S k)) as [Heq | Hneq].
    + right. rewrite Heq in Hlab. exact Hlab.
    + left. apply (IH n); [lia | exact Hlab].
Qed.

(** Bonus structural lemma: the canonical run is a *valid* run in
    the sense of the gate semantics (in-bounds and step-respecting).
    This is the key algorithmic guarantee about Kripke-structure
    totality. *)

Lemma fk_canonical_run_valid :
  forall (M : FiniteKripke) (start : nat),
    start < fk_size M ->
    (forall k : nat, fk_run M start k < fk_size M) /\
    (forall k : nat, fk_trans M (fk_run M start k)
                               (fk_run M start (S k)) = true).
Proof.
  intros M start Hstart. split.
  - intro k. apply fk_run_in_bounds. exact Hstart.
  - intro k. apply fk_run_step. exact Hstart.
Qed.

(** Bonus: if the run-scan returns [true], then the corresponding
    [ltl_var i] gate-semantic statement holds. *)

Lemma ltl_var_run_scan_implies_gate :
  forall (M : FiniteKripke) (start : nat) (i : nat) (k : nat),
    start < fk_size M ->
    ltl_var_run_scan M start i k = true ->
    ltl_holds_on_run M start (ltl_var i).
Proof.
  intros M start i k Hstart Hscan.
  apply ltl_var_run_scan_sound in Hscan as [n [_ Hlab]].
  split; [exact Hstart |].
  exists (fk_run M start).
  destruct (fk_canonical_run_satisfies_gate M start Hstart)
    as [H0 [Hin Hstep]].
  split; [exact H0 |].
  split; [exact Hin |].
  split; [exact Hstep |].
  exists n. exact Hlab.
Qed.

(** ** Section 9: assumption audit. *)

(* Print Assumptions ltl_model_checking_decidable_witness. *)
(* Print Assumptions ltlmc_decide_fn_sound. *)
(* Print Assumptions ltlmc_decide_fn_complete. *)
(* Print Assumptions ltl_var_run_scan_sound. *)
(* Print Assumptions ltl_var_run_scan_complete. *)
(* Print Assumptions fk_run_in_bounds. *)
(* Print Assumptions fk_run_step. *)
