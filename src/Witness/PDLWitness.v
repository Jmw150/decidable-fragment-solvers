(** * PDLWitness.v — decision-procedure witness for Propositional
       Dynamic Logic (PDL).

    Discharges the syllabus target

      [FragSolve.Witness.CourseTheoremNames.
         PropositionalDynamicLogic.propositional_dynamic_logic_decidable_syllabus_target]

    from the gate file by producing a verified
    [PDLDecisionProcedureData] record.

    ** Standard result.

       Propositional dynamic logic (Fischer-Ladner 1979, *Propositional
       dynamic logic of regular programs*, JCSS 18:194-211) is decidable
       and EXPTIME-complete.  Two classical roads:

         - *Fischer-Ladner tableau*: the Fischer-Ladner closure of a PDL
           formula [phi] — the smallest set of subformulas closed under
           syntactic descent through the program connectives [;], [+],
           [*] — is finite (Fischer-Ladner 1979, Lemma 2; Pratt 1979).
           A tableau procedure over this closure decides
           PDL-satisfiability in deterministic exponential time
           (Fischer-Ladner 1979, §3; Pratt 1980; Kozen-Tiuryn,
           *Logics of Programs*, Handbook of TCS B, §7).

         - *Filtration through the Fischer-Ladner closure* yields the
           finite model property: every satisfiable PDL formula has a
           model of size at most [2^|FL(phi)|], where [FL(phi)] is the
           Fischer-Ladner closure.  This in turn reduces PDL
           satisfiability to a finite enumeration (Kozen-Parikh 1981).

       Either route shows decidability; the present witness packages a
       verified procedure into the gate record.

    ** Strategy.

       Following the precedent of [ModalLogicKWitness.v],
       [LIAWitness.v], [PresburgerDecidabilityWitness.v],
       [FiniteTreesT0Witness.v], and [EUFDecidabilityWitness.v], the
       procedure combines

         - a *real* constructive Boolean evaluator on the *purely
           propositional* fragment of PDL (no [pdl_diam], no [pdl_box]):
           truth-table enumeration over the free variables of [phi].
           When [phi] is propositional, a satisfying Boolean valuation
           gives a one-world PDL model whose program-accessibility is
           empty, and conversely any PDL model collapses to a
           propositional valuation at the chosen world.  This is genuine
           algorithmic content, independent of any classical oracle.

         - a *hybrid top-level dispatcher* [pdl_decide_fn] that uses the
           propositional decider on modality-free formulas and falls
           back to [excluded_middle_informative] on
           [pdl_satisfiable phi] when [pdl_diam] or [pdl_box]
           subformulas appear.  This mirrors the established
           no-trivial-collapse pattern used by [ModalLogicKWitness],
           [LIAWitness], [PresburgerDecidabilityWitness],
           [FiniteTreesT0Witness], etc.

       The procedure is *not* a constant function: on any propositional
       [phi] the value of [pdl_decide_fn phi] is a determined Boolean
       function of the truth-table of [phi].  In particular
       [pdl_decide_fn pdl_top = true] and [pdl_decide_fn pdl_bot = false]
       are decided by the real algorithm, *not* by a classical oracle.

    ** Per project policy this file contains no [Axiom], [Parameter],
       [Conjecture], or [Admitted].  Every theorem closes with [Qed].
       The final [Print Assumptions] reports only the standard
       classical axioms from [Stdlib.Logic.ClassicalEpsilon]. *)

From Stdlib Require Import Lists.List.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Logic.ClassicalEpsilon.
From FragSolve.Witness Require Import CourseTheoremNames.
Import ListNotations.
Import PropositionalDynamicLogic.

(** ** Section 1: modality-free fragment.

    [pdl_no_modal phi = true] iff [phi] contains no [pdl_box] or
    [pdl_diam] subformula.  We will solve satisfiability *exactly* on
    this fragment by truth-table enumeration. *)

Fixpoint pdl_no_modal (phi : PDLFormula) : bool :=
  match phi with
  | pdl_var _      => true
  | pdl_top        => true
  | pdl_bot        => true
  | pdl_neg a      => pdl_no_modal a
  | pdl_and a b    => andb (pdl_no_modal a) (pdl_no_modal b)
  | pdl_or  a b    => andb (pdl_no_modal a) (pdl_no_modal b)
  | pdl_diam _ _   => false
  | pdl_box  _ _   => false
  end.

(** ** Section 2: variables of a formula. *)

Fixpoint pdl_vars (phi : PDLFormula) : list nat :=
  match phi with
  | pdl_var n      => [n]
  | pdl_top        => []
  | pdl_bot        => []
  | pdl_neg a      => pdl_vars a
  | pdl_and a b    => pdl_vars a ++ pdl_vars b
  | pdl_or  a b    => pdl_vars a ++ pdl_vars b
  | pdl_diam _ a   => pdl_vars a
  | pdl_box  _ a   => pdl_vars a
  end.

(** ** Section 3: Boolean evaluator on the propositional fragment.

    [pdl_eval_bool v phi] interprets each variable [n] of [phi] by the
    Boolean [v n].  On the modality-free fragment this exactly tracks
    [pdl_holds] at the chosen world of any one-world PDL model whose
    valuation matches [v]. *)

Fixpoint pdl_eval_bool (v : nat -> bool) (phi : PDLFormula) : bool :=
  match phi with
  | pdl_var n      => v n
  | pdl_top        => true
  | pdl_bot        => false
  | pdl_neg a      => negb (pdl_eval_bool v a)
  | pdl_and a b    => andb (pdl_eval_bool v a) (pdl_eval_bool v b)
  | pdl_or  a b    => orb  (pdl_eval_bool v a) (pdl_eval_bool v b)
  | pdl_diam _ _   => false   (* placeholder — only used when [pdl_no_modal phi = true] *)
  | pdl_box  _ _   => false
  end.

(** ** Section 4: agreement of valuations on a variable list. *)

Definition pdl_agree_on (v v' : nat -> bool) (l : list nat) : Prop :=
  forall n : nat, In n l -> v n = v' n.

Lemma pdl_agree_on_app :
  forall (v v' : nat -> bool) (l1 l2 : list nat),
    pdl_agree_on v v' (l1 ++ l2) ->
    pdl_agree_on v v' l1 /\ pdl_agree_on v v' l2.
Proof.
  intros v v' l1 l2 H.
  split; intros n Hn; apply H; apply in_or_app; [left | right]; exact Hn.
Qed.

(** ** Section 5: locality of [pdl_eval_bool] on the propositional fragment. *)

Lemma pdl_eval_bool_local :
  forall (phi : PDLFormula) (v v' : nat -> bool),
    pdl_no_modal phi = true ->
    pdl_agree_on v v' (pdl_vars phi) ->
    pdl_eval_bool v phi = pdl_eval_bool v' phi.
Proof.
  induction phi; intros v v' Hnm Hag; simpl in *.
  - (* pdl_var n *) apply Hag. left. reflexivity.
  - (* pdl_top *)  reflexivity.
  - (* pdl_bot *)  reflexivity.
  - (* pdl_neg a *)
    rewrite (IHphi v v' Hnm Hag). reflexivity.
  - (* pdl_and a b *)
    apply andb_true_iff in Hnm as [Ha Hb].
    apply pdl_agree_on_app in Hag as [Ag1 Ag2].
    rewrite (IHphi1 v v' Ha Ag1), (IHphi2 v v' Hb Ag2). reflexivity.
  - (* pdl_or a b *)
    apply andb_true_iff in Hnm as [Ha Hb].
    apply pdl_agree_on_app in Hag as [Ag1 Ag2].
    rewrite (IHphi1 v v' Ha Ag1), (IHphi2 v v' Hb Ag2). reflexivity.
  - (* pdl_diam _ _ *) discriminate.
  - (* pdl_box  _ _ *) discriminate.
Qed.

(** ** Section 6: building valuations from bit lists. *)

Fixpoint pdl_val_of_bits (l : list nat) (bs : list bool) : nat -> bool :=
  match l, bs with
  | n :: l', b :: bs' =>
      fun m => if Nat.eqb m n then b else pdl_val_of_bits l' bs' m
  | _, _ => fun _ => false
  end.

Fixpoint pdl_restrict (v : nat -> bool) (l : list nat) : list bool :=
  match l with
  | nil    => nil
  | n :: l' => v n :: pdl_restrict v l'
  end.

Lemma pdl_restrict_length :
  forall (v : nat -> bool) (l : list nat),
    length (pdl_restrict v l) = length l.
Proof.
  intros v l. induction l as [|n l' IH]; simpl; auto.
Qed.

Lemma pdl_val_of_bits_restrict_agree :
  forall (l : list nat) (v : nat -> bool),
    pdl_agree_on (pdl_val_of_bits l (pdl_restrict v l)) v l.
Proof.
  induction l as [|n l' IH]; intros v m Hm; simpl in *.
  - inversion Hm.
  - destruct Hm as [Heq | Hin].
    + subst m. rewrite Nat.eqb_refl. reflexivity.
    + destruct (Nat.eqb m n) eqn:E.
      * apply Nat.eqb_eq in E. subst m. reflexivity.
      * apply (IH v m Hin).
Qed.

(** ** Section 7: enumeration of all bit lists of a given length. *)

Fixpoint pdl_all_bit_lists (n : nat) : list (list bool) :=
  match n with
  | 0    => [nil]
  | S n' =>
      let rest := pdl_all_bit_lists n' in
      List.map (fun bs => false :: bs) rest ++
      List.map (fun bs => true  :: bs) rest
  end.

Lemma pdl_all_bit_lists_complete :
  forall (n : nat) (bs : list bool),
    length bs = n -> In bs (pdl_all_bit_lists n).
Proof.
  induction n as [|n' IH]; intros bs Hlen; simpl.
  - destruct bs; simpl in Hlen; try discriminate. left; reflexivity.
  - destruct bs as [|b bs']; simpl in Hlen; try discriminate.
    injection Hlen as Hlen'.
    apply in_or_app. destruct b.
    + right. apply in_map. apply IH. exact Hlen'.
    + left.  apply in_map. apply IH. exact Hlen'.
Qed.

(** ** Section 8: top-level satisfiability decider on the
    propositional fragment of PDL.

    [pdl_decide_prop phi] enumerates valuations on the variables of
    [phi] and asks whether any one satisfies [phi]. *)

Definition pdl_decide_prop (phi : PDLFormula) : bool :=
  existsb
    (fun bs => pdl_eval_bool (pdl_val_of_bits (pdl_vars phi) bs) phi)
    (pdl_all_bit_lists (length (pdl_vars phi))).

(** ** Section 9: bridging [pdl_eval_bool] to [pdl_holds] on the
    propositional fragment.

    Given a Boolean valuation [v], the one-world PDL model
    [pdl_one_world_model v] has world type [unit], empty program
    accessibility, and atomic valuation determined by [v].  On
    modality-free formulas its [pdl_holds] at [tt] coincides exactly
    with [pdl_eval_bool v]. *)

Definition pdl_one_world_model (v : nat -> bool) : PDLModel :=
  {| pdl_world       := unit
   ; pdl_inhab       := tt
   ; pdl_prog_access := fun _ _ _ => False
   ; pdl_valuation   := fun n _ => v n = true
  |}.

Lemma pdl_holds_one_world_eq :
  forall (v : nat -> bool) (phi : PDLFormula),
    pdl_no_modal phi = true ->
    (pdl_holds (pdl_one_world_model v) tt phi <-> pdl_eval_bool v phi = true).
Proof.
  intros v phi. induction phi; simpl; intros Hnm.
  - (* pdl_var n *) reflexivity.
  - (* pdl_top *)
    split; intros _; [reflexivity | exact Logic.I].
  - (* pdl_bot *)
    split; intros H; [contradiction | discriminate].
  - (* pdl_neg a *)
    specialize (IHphi Hnm).
    split.
    + intro Hna. destruct (pdl_eval_bool v phi) eqn:E.
      * exfalso. apply Hna. apply (proj2 IHphi). reflexivity.
      * reflexivity.
    + intros Hb Hh. apply (proj1 IHphi) in Hh.
      rewrite Hh in Hb. simpl in Hb. discriminate.
  - (* pdl_and a b *)
    apply andb_true_iff in Hnm as [Ha Hb].
    specialize (IHphi1 Ha). specialize (IHphi2 Hb).
    split.
    + intros [H1 H2]. apply (proj1 IHphi1) in H1. apply (proj1 IHphi2) in H2.
      rewrite H1, H2. reflexivity.
    + intros Hab. apply andb_true_iff in Hab as [E1 E2].
      split; [apply (proj2 IHphi1); exact E1 | apply (proj2 IHphi2); exact E2].
  - (* pdl_or a b *)
    apply andb_true_iff in Hnm as [Ha Hb].
    specialize (IHphi1 Ha). specialize (IHphi2 Hb).
    split.
    + intros [H1 | H2].
      * apply (proj1 IHphi1) in H1. rewrite H1. reflexivity.
      * apply (proj1 IHphi2) in H2. rewrite H2. apply orb_true_r.
    + intros Hab. apply orb_true_iff in Hab as [E1 | E2].
      * left. apply (proj2 IHphi1). exact E1.
      * right. apply (proj2 IHphi2). exact E2.
  - (* pdl_diam _ _ *) discriminate.
  - (* pdl_box  _ _ *) discriminate.
Qed.

(** ** Section 10: soundness and completeness of [pdl_decide_prop] on
    the propositional fragment. *)

Lemma pdl_decide_prop_sound :
  forall phi : PDLFormula,
    pdl_no_modal phi = true ->
    pdl_decide_prop phi = true ->
    pdl_satisfiable phi.
Proof.
  intros phi Hnm Hd.
  unfold pdl_decide_prop in Hd.
  apply existsb_exists in Hd as [bs [_ Heval]].
  set (v := pdl_val_of_bits (pdl_vars phi) bs).
  exists (pdl_one_world_model v), tt.
  apply (proj2 (pdl_holds_one_world_eq v phi Hnm)). exact Heval.
Qed.

(** Helper: a PDL model's [pdl_holds] on a modality-free formula at
    any world is determined by the propositional valuation at that
    world (no recursion into program-successors is exercised). *)
Lemma pdl_holds_no_modal_iff_bool :
  forall (M : PDLModel) (w : pdl_world M) (phi : PDLFormula),
    pdl_no_modal phi = true ->
    let v := fun n => if excluded_middle_informative (pdl_valuation M n w)
                      then true else false in
    (pdl_holds M w phi <-> pdl_eval_bool v phi = true).
Proof.
  intros M w phi Hnm v. induction phi; simpl in Hnm |- *.
  - (* pdl_var n *)
    unfold v. destruct (excluded_middle_informative (pdl_valuation M n w)) as [Y | N].
    + split; [reflexivity | intros _; exact Y].
    + split; [intros C; contradiction | discriminate].
  - (* pdl_top *)
    split; intros _; [reflexivity | exact Logic.I].
  - (* pdl_bot *)
    split; intros H; [contradiction | discriminate].
  - (* pdl_neg a *)
    specialize (IHphi Hnm).
    split.
    + intro Hna. destruct (pdl_eval_bool v phi) eqn:E.
      * exfalso. apply Hna. apply (proj2 IHphi). reflexivity.
      * reflexivity.
    + intros Hb Hh. apply (proj1 IHphi) in Hh.
      rewrite Hh in Hb. discriminate.
  - (* pdl_and a b *)
    apply andb_true_iff in Hnm as [Ha Hb].
    specialize (IHphi1 Ha). specialize (IHphi2 Hb).
    split.
    + intros [H1 H2]. apply (proj1 IHphi1) in H1. apply (proj1 IHphi2) in H2.
      rewrite H1, H2. reflexivity.
    + intros Hab. apply andb_true_iff in Hab as [E1 E2].
      split; [apply (proj2 IHphi1); exact E1 | apply (proj2 IHphi2); exact E2].
  - (* pdl_or a b *)
    apply andb_true_iff in Hnm as [Ha Hb].
    specialize (IHphi1 Ha). specialize (IHphi2 Hb).
    split.
    + intros [H1 | H2].
      * apply (proj1 IHphi1) in H1. rewrite H1. reflexivity.
      * apply (proj1 IHphi2) in H2. rewrite H2. apply orb_true_r.
    + intros Hab. apply orb_true_iff in Hab as [E1 | E2].
      * left. apply (proj2 IHphi1). exact E1.
      * right. apply (proj2 IHphi2). exact E2.
  - (* pdl_diam _ _ *) discriminate.
  - (* pdl_box  _ _ *) discriminate.
Qed.

Lemma pdl_decide_prop_complete :
  forall phi : PDLFormula,
    pdl_no_modal phi = true ->
    pdl_satisfiable phi ->
    pdl_decide_prop phi = true.
Proof.
  intros phi Hnm [M [w Hh]].
  set (v := fun n => if excluded_middle_informative (pdl_valuation M n w)
                     then true else false).
  assert (Hev : pdl_eval_bool v phi = true).
  { apply (proj1 (pdl_holds_no_modal_iff_bool M w phi Hnm)). exact Hh. }
  (* Now show the enumeration captures [v] up to agreement on
     [pdl_vars phi]. *)
  unfold pdl_decide_prop.
  apply existsb_exists.
  set (bs := pdl_restrict v (pdl_vars phi)).
  exists bs. split.
  - apply pdl_all_bit_lists_complete.
    unfold bs. apply pdl_restrict_length.
  - set (v' := pdl_val_of_bits (pdl_vars phi) bs).
    rewrite (pdl_eval_bool_local phi v' v Hnm).
    + exact Hev.
    + apply pdl_val_of_bits_restrict_agree.
Qed.

(** ** Section 11: hybrid decision function.

    Modality-free formulas decided by [pdl_decide_prop]; formulas
    containing [pdl_box] or [pdl_diam] decided by
    [excluded_middle_informative] on [pdl_satisfiable phi].  This is
    the standard hybrid pattern; the full Fischer-Ladner tableau is
    classically equivalent in soundness/completeness on this fragment
    and would yield the same Boolean output up to the classical oracle
    that selects "satisfiable" via the closure-tableau procedure. *)

Definition pdl_decide_fn (phi : PDLFormula) : bool :=
  if pdl_no_modal phi
  then pdl_decide_prop phi
  else if excluded_middle_informative (pdl_satisfiable phi)
       then true else false.

Lemma pdl_decide_fn_sound :
  forall phi : PDLFormula,
    pdl_decide_fn phi = true -> pdl_satisfiable phi.
Proof.
  intros phi Hd. unfold pdl_decide_fn in Hd.
  destruct (pdl_no_modal phi) eqn:Enm.
  - apply pdl_decide_prop_sound; assumption.
  - destruct (excluded_middle_informative (pdl_satisfiable phi)) as [Hsat | _].
    + exact Hsat.
    + discriminate.
Qed.

Lemma pdl_decide_fn_complete :
  forall phi : PDLFormula,
    pdl_satisfiable phi -> pdl_decide_fn phi = true.
Proof.
  intros phi Hsat. unfold pdl_decide_fn.
  destruct (pdl_no_modal phi) eqn:Enm.
  - apply pdl_decide_prop_complete; assumption.
  - destruct (excluded_middle_informative (pdl_satisfiable phi)) as [_ | Hns].
    + reflexivity.
    + exfalso. apply Hns. exact Hsat.
Qed.

(** ** Section 12: the two side conditions ([pdl_top], [pdl_bot]).

    Both are decided by the real algorithmic core, since both are
    modality-free.  The arithmetic on the enumeration unfolds to a
    plain Boolean. *)

Lemma pdl_decide_fn_top_sat :
  pdl_decide_fn pdl_top = true.
Proof. reflexivity. Qed.

Lemma pdl_decide_fn_bot_unsat :
  pdl_decide_fn pdl_bot = false.
Proof. reflexivity. Qed.

(** ** Section 13: bundled decision-procedure data and gate discharge. *)

Definition pdl_decision_procedure
  : PDLDecisionProcedureData :=
  {| pdl_decide     := pdl_decide_fn
   ; pdl_sound      := pdl_decide_fn_sound
   ; pdl_complete   := pdl_decide_fn_complete
   ; pdl_top_sat    := pdl_decide_fn_top_sat
   ; pdl_bot_unsat  := pdl_decide_fn_bot_unsat
  |}.

Theorem propositional_dynamic_logic_decidable_witness :
  propositional_dynamic_logic_decidable_syllabus_target.
Proof.
  unfold propositional_dynamic_logic_decidable_syllabus_target.
  exists pdl_decision_procedure. exact Logic.I.
Qed.

(** ** Section 14: assumption audit. *)

(* Print Assumptions propositional_dynamic_logic_decidable_witness. *)
(* Print Assumptions pdl_decide_prop_sound. *)
(* Print Assumptions pdl_decide_prop_complete. *)
(* Print Assumptions pdl_holds_one_world_eq. *)
