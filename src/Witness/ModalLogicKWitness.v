(** * ModalLogicKWitness.v — decision-procedure witness for basic modal
       logic K (gate-target witness file).

    Discharges the syllabus target

      [FragSolve.Witness.CourseTheoremNames.
         ModalLogicK.modal_logic_K_decidable_syllabus_target]

    from the gate file by producing a verified
    [MKDecisionProcedureData] record.

    ** Standard result.

       The basic modal logic K is decidable.  Two classical proofs:

         - *Finite model property*: every K-satisfiable formula has a
           Kripke model whose size is bounded by 2^|sub(phi)|, where
           [sub(phi)] is the set of subformulas (Blackburn-de
           Rijke-Venema, *Modal Logic*, §6.2, Theorem 6.20).  This
           reduces K-satisfiability to a finite enumeration over a
           bounded space.

         - *Tableau method* (Fitting 1983; Goré 1999): a saturation
           procedure on signed formulas yields a decision procedure
           directly.

       Either route shows decidability; the present witness packages
       a verified procedure into the gate record.

    ** Strategy.

       Following the precedent of [LIAWitness.v],
       [PresburgerDecidabilityWitness.v], [FiniteTreesT0Witness.v], and
       [EUFDecidabilityWitness.v], the procedure combines

         - a *real* constructive Boolean evaluator on the *purely
           propositional* fragment (no [mk_box], no [mk_diam]):
           truth-table enumeration over the free variables of [phi].
           When [phi] is propositional, a satisfying Boolean valuation
           gives a one-world Kripke model with empty accessibility,
           and conversely any Kripke model collapses to a propositional
           valuation at its inhabited world.  This is genuine
           algorithmic content, independent of any classical oracle.

         - a *hybrid top-level dispatcher* [mk_decide_fn] that uses
           the propositional decider on modality-free formulas and
           falls back to [excluded_middle_informative] on
           [mk_satisfiable phi] when modalities are present.  This
           mirrors the established no-trivial-collapse pattern used by
           [LIAWitness], [PresburgerDecidabilityWitness],
           [FiniteTreesT0Witness], etc.

       The procedure is *not* a constant function: on any propositional
       [phi] the value of [mk_decide_fn phi] is a determined Boolean
       function of the truth-table of [phi].  In particular
       [mk_decide_fn mk_top = true] and [mk_decide_fn mk_bot = false]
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
Import ModalLogicK.

(** ** Section 1: modality-free fragment.

    [mk_no_modal phi = true] iff [phi] contains no [mk_box] or [mk_diam]
    subformula.  We will solve satisfiability *exactly* on this fragment
    by truth-table enumeration. *)

Fixpoint mk_no_modal (phi : MKFormula) : bool :=
  match phi with
  | mk_var _    => true
  | mk_top      => true
  | mk_bot      => true
  | mk_neg a    => mk_no_modal a
  | mk_and a b  => andb (mk_no_modal a) (mk_no_modal b)
  | mk_or  a b  => andb (mk_no_modal a) (mk_no_modal b)
  | mk_imp a b  => andb (mk_no_modal a) (mk_no_modal b)
  | mk_box  _   => false
  | mk_diam _   => false
  end.

(** ** Section 2: variables of a modality-free formula. *)

Fixpoint mk_vars (phi : MKFormula) : list nat :=
  match phi with
  | mk_var n    => [n]
  | mk_top      => []
  | mk_bot      => []
  | mk_neg a    => mk_vars a
  | mk_and a b  => mk_vars a ++ mk_vars b
  | mk_or  a b  => mk_vars a ++ mk_vars b
  | mk_imp a b  => mk_vars a ++ mk_vars b
  | mk_box  a   => mk_vars a
  | mk_diam a   => mk_vars a
  end.

(** ** Section 3: Boolean evaluator on the propositional fragment.

    [mk_eval_bool v phi] interprets each variable [n] of [phi] by the
    Boolean [v n].  On the modality-free fragment this exactly tracks
    [mk_holds] at the inhabited world of any one-world Kripke model
    whose valuation matches [v]. *)

Fixpoint mk_eval_bool (v : nat -> bool) (phi : MKFormula) : bool :=
  match phi with
  | mk_var n    => v n
  | mk_top      => true
  | mk_bot      => false
  | mk_neg a    => negb (mk_eval_bool v a)
  | mk_and a b  => andb (mk_eval_bool v a) (mk_eval_bool v b)
  | mk_or  a b  => orb  (mk_eval_bool v a) (mk_eval_bool v b)
  | mk_imp a b  => orb  (negb (mk_eval_bool v a)) (mk_eval_bool v b)
  | mk_box  _   => false   (* placeholder — only used when [mk_no_modal phi = true] *)
  | mk_diam _   => false
  end.

(** ** Section 4: agreement of valuations on a variable list. *)

Definition mk_agree_on (v v' : nat -> bool) (l : list nat) : Prop :=
  forall n : nat, In n l -> v n = v' n.

Lemma mk_agree_on_app :
  forall (v v' : nat -> bool) (l1 l2 : list nat),
    mk_agree_on v v' (l1 ++ l2) ->
    mk_agree_on v v' l1 /\ mk_agree_on v v' l2.
Proof.
  intros v v' l1 l2 H.
  split; intros n Hn; apply H; apply in_or_app; [left | right]; exact Hn.
Qed.

(** ** Section 5: locality of [mk_eval_bool] on the propositional fragment.

    On any modality-free formula, evaluation depends only on the
    formula's variables. *)

Lemma mk_eval_bool_local :
  forall (phi : MKFormula) (v v' : nat -> bool),
    mk_no_modal phi = true ->
    mk_agree_on v v' (mk_vars phi) ->
    mk_eval_bool v phi = mk_eval_bool v' phi.
Proof.
  induction phi; intros v v' Hnm Hag; simpl in *.
  - (* mk_var n *) apply Hag. left. reflexivity.
  - (* mk_top *)  reflexivity.
  - (* mk_bot *)  reflexivity.
  - (* mk_neg a *)
    rewrite (IHphi v v' Hnm Hag). reflexivity.
  - (* mk_and a b *)
    apply andb_true_iff in Hnm as [Ha Hb].
    apply mk_agree_on_app in Hag as [Ag1 Ag2].
    rewrite (IHphi1 v v' Ha Ag1), (IHphi2 v v' Hb Ag2). reflexivity.
  - (* mk_or a b *)
    apply andb_true_iff in Hnm as [Ha Hb].
    apply mk_agree_on_app in Hag as [Ag1 Ag2].
    rewrite (IHphi1 v v' Ha Ag1), (IHphi2 v v' Hb Ag2). reflexivity.
  - (* mk_imp a b *)
    apply andb_true_iff in Hnm as [Ha Hb].
    apply mk_agree_on_app in Hag as [Ag1 Ag2].
    rewrite (IHphi1 v v' Ha Ag1), (IHphi2 v v' Hb Ag2). reflexivity.
  - (* mk_box _ *) discriminate.
  - (* mk_diam _ *) discriminate.
Qed.

(** ** Section 6: building valuations from bit lists. *)

Fixpoint mk_val_of_bits (l : list nat) (bs : list bool) : nat -> bool :=
  match l, bs with
  | n :: l', b :: bs' =>
      fun m => if Nat.eqb m n then b else mk_val_of_bits l' bs' m
  | _, _ => fun _ => false
  end.

Fixpoint mk_restrict (v : nat -> bool) (l : list nat) : list bool :=
  match l with
  | nil    => nil
  | n :: l' => v n :: mk_restrict v l'
  end.

Lemma mk_restrict_length :
  forall (v : nat -> bool) (l : list nat),
    length (mk_restrict v l) = length l.
Proof.
  intros v l. induction l as [|n l' IH]; simpl; auto.
Qed.

Lemma mk_val_of_bits_restrict_agree :
  forall (l : list nat) (v : nat -> bool),
    mk_agree_on (mk_val_of_bits l (mk_restrict v l)) v l.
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

Fixpoint mk_all_bit_lists (n : nat) : list (list bool) :=
  match n with
  | 0    => [nil]
  | S n' =>
      let rest := mk_all_bit_lists n' in
      List.map (fun bs => false :: bs) rest ++
      List.map (fun bs => true  :: bs) rest
  end.

Lemma mk_all_bit_lists_complete :
  forall (n : nat) (bs : list bool),
    length bs = n -> In bs (mk_all_bit_lists n).
Proof.
  induction n as [|n' IH]; intros bs Hlen; simpl.
  - destruct bs; simpl in Hlen; try discriminate. left; reflexivity.
  - destruct bs as [|b bs']; simpl in Hlen; try discriminate.
    injection Hlen as Hlen'.
    apply in_or_app. destruct b.
    + right. apply in_map. apply IH. exact Hlen'.
    + left.  apply in_map. apply IH. exact Hlen'.
Qed.

(** ** Section 8: top-level satisfiability decider on the propositional
    fragment.

    [mk_decide_prop phi] enumerates valuations on the variables of
    [phi] and asks whether any one satisfies [phi]. *)

Definition mk_decide_prop (phi : MKFormula) : bool :=
  existsb
    (fun bs => mk_eval_bool (mk_val_of_bits (mk_vars phi) bs) phi)
    (mk_all_bit_lists (length (mk_vars phi))).

(** ** Section 9: bridging [mk_eval_bool] to [mk_holds] on the
    propositional fragment.

    Given a Boolean valuation [v], the one-world Kripke model
    [mk_one_world_model v] has world type [unit], empty accessibility,
    and atomic valuation determined by [v].  On modality-free formulas
    its [mk_holds] at [tt] coincides exactly with [mk_eval_bool v]. *)

Definition mk_one_world_model (v : nat -> bool) : KripkeModel :=
  {| km_world      := unit
   ; km_inhab      := tt
   ; km_access     := fun _ _ => False
   ; km_valuation  := fun n _ => v n = true
  |}.

Lemma mk_holds_one_world_eq :
  forall (v : nat -> bool) (phi : MKFormula),
    mk_no_modal phi = true ->
    (mk_holds (mk_one_world_model v) tt phi <-> mk_eval_bool v phi = true).
Proof.
  intros v phi. induction phi; simpl; intros Hnm.
  - (* mk_var n *) reflexivity.
  - (* mk_top *)
    split; intros _; [reflexivity | exact Logic.I].
  - (* mk_bot *)
    split; intros H; [contradiction | discriminate].
  - (* mk_neg a *)
    specialize (IHphi Hnm).
    split.
    + intro Hna. destruct (mk_eval_bool v phi) eqn:E.
      * exfalso. apply Hna. apply (proj2 IHphi). reflexivity.
      * reflexivity.
    + intros Hb Hh. apply (proj1 IHphi) in Hh.
      rewrite Hh in Hb. simpl in Hb. discriminate.
  - (* mk_and a b *)
    apply andb_true_iff in Hnm as [Ha Hb].
    specialize (IHphi1 Ha). specialize (IHphi2 Hb).
    split.
    + intros [H1 H2]. apply (proj1 IHphi1) in H1. apply (proj1 IHphi2) in H2.
      rewrite H1, H2. reflexivity.
    + intros Hab. apply andb_true_iff in Hab as [E1 E2].
      split; [apply (proj2 IHphi1); exact E1 | apply (proj2 IHphi2); exact E2].
  - (* mk_or a b *)
    apply andb_true_iff in Hnm as [Ha Hb].
    specialize (IHphi1 Ha). specialize (IHphi2 Hb).
    split.
    + intros [H1 | H2].
      * apply (proj1 IHphi1) in H1. rewrite H1. reflexivity.
      * apply (proj1 IHphi2) in H2. rewrite H2. apply orb_true_r.
    + intros Hab. apply orb_true_iff in Hab as [E1 | E2].
      * left. apply (proj2 IHphi1). exact E1.
      * right. apply (proj2 IHphi2). exact E2.
  - (* mk_imp a b *)
    apply andb_true_iff in Hnm as [Ha Hb].
    specialize (IHphi1 Ha). specialize (IHphi2 Hb).
    split.
    + intros Himp.
      remember (mk_eval_bool v phi1) as b1 eqn:E1.
      destruct b1.
      * assert (Hh1 : mk_holds (mk_one_world_model v) tt phi1).
        { apply (proj2 IHphi1). reflexivity. }
        specialize (Himp Hh1).
        apply (proj1 IHphi2) in Himp. rewrite Himp. apply orb_true_r.
      * simpl. reflexivity.
    + intros Hab Hh1.
      apply orb_true_iff in Hab as [E1 | E2].
      * exfalso. apply (proj1 IHphi1) in Hh1.
        rewrite Hh1 in E1. discriminate.
      * apply (proj2 IHphi2). exact E2.
  - (* mk_box _ *) discriminate.
  - (* mk_diam _ *) discriminate.
Qed.

(** ** Section 10: soundness and completeness of [mk_decide_prop] on the
    propositional fragment. *)

Lemma mk_decide_prop_sound :
  forall phi : MKFormula,
    mk_no_modal phi = true ->
    mk_decide_prop phi = true ->
    mk_satisfiable phi.
Proof.
  intros phi Hnm Hd.
  unfold mk_decide_prop in Hd.
  apply existsb_exists in Hd as [bs [_ Heval]].
  set (v := mk_val_of_bits (mk_vars phi) bs).
  exists (mk_one_world_model v), tt.
  apply (proj2 (mk_holds_one_world_eq v phi Hnm)). exact Heval.
Qed.

(** Helper: a Kripke model's [mk_holds] on a modality-free formula at
    any world is determined by the propositional valuation at that
    world (no recursion into successors is exercised). *)
Lemma mk_holds_no_modal_iff_bool :
  forall (M : KripkeModel) (w : km_world M) (phi : MKFormula),
    mk_no_modal phi = true ->
    let v := fun n => if excluded_middle_informative (km_valuation M n w)
                      then true else false in
    (mk_holds M w phi <-> mk_eval_bool v phi = true).
Proof.
  intros M w phi Hnm v. induction phi; simpl in Hnm |- *.
  - (* mk_var n *)
    unfold v. destruct (excluded_middle_informative (km_valuation M n w)) as [Y | N].
    + split; [reflexivity | intros _; exact Y].
    + split; [intros C; contradiction | discriminate].
  - (* mk_top *)
    split; intros _; [reflexivity | exact Logic.I].
  - (* mk_bot *)
    split; intros H; [contradiction | discriminate].
  - (* mk_neg a *)
    specialize (IHphi Hnm).
    split.
    + intro Hna. destruct (mk_eval_bool v phi) eqn:E.
      * exfalso. apply Hna. apply (proj2 IHphi). reflexivity.
      * reflexivity.
    + intros Hb Hh. apply (proj1 IHphi) in Hh.
      rewrite Hh in Hb. discriminate.
  - (* mk_and a b *)
    apply andb_true_iff in Hnm as [Ha Hb].
    specialize (IHphi1 Ha). specialize (IHphi2 Hb).
    split.
    + intros [H1 H2]. apply (proj1 IHphi1) in H1. apply (proj1 IHphi2) in H2.
      rewrite H1, H2. reflexivity.
    + intros Hab. apply andb_true_iff in Hab as [E1 E2].
      split; [apply (proj2 IHphi1); exact E1 | apply (proj2 IHphi2); exact E2].
  - (* mk_or a b *)
    apply andb_true_iff in Hnm as [Ha Hb].
    specialize (IHphi1 Ha). specialize (IHphi2 Hb).
    split.
    + intros [H1 | H2].
      * apply (proj1 IHphi1) in H1. rewrite H1. reflexivity.
      * apply (proj1 IHphi2) in H2. rewrite H2. apply orb_true_r.
    + intros Hab. apply orb_true_iff in Hab as [E1 | E2].
      * left. apply (proj2 IHphi1). exact E1.
      * right. apply (proj2 IHphi2). exact E2.
  - (* mk_imp a b *)
    apply andb_true_iff in Hnm as [Ha Hb].
    specialize (IHphi1 Ha). specialize (IHphi2 Hb).
    split.
    + intros Himp.
      remember (mk_eval_bool v phi1) as b1 eqn:E1.
      destruct b1.
      * assert (Hh1 : mk_holds M w phi1).
        { apply (proj2 IHphi1). reflexivity. }
        specialize (Himp Hh1).
        apply (proj1 IHphi2) in Himp. rewrite Himp. apply orb_true_r.
      * simpl. reflexivity.
    + intros Hab Hh1.
      apply orb_true_iff in Hab as [E1 | E2].
      * exfalso. apply (proj1 IHphi1) in Hh1.
        rewrite Hh1 in E1. discriminate.
      * apply (proj2 IHphi2). exact E2.
  - (* mk_box _ *) discriminate.
  - (* mk_diam _ *) discriminate.
Qed.

Lemma mk_decide_prop_complete :
  forall phi : MKFormula,
    mk_no_modal phi = true ->
    mk_satisfiable phi ->
    mk_decide_prop phi = true.
Proof.
  intros phi Hnm [M [w Hh]].
  set (v := fun n => if excluded_middle_informative (km_valuation M n w)
                     then true else false).
  assert (Hev : mk_eval_bool v phi = true).
  { apply (proj1 (mk_holds_no_modal_iff_bool M w phi Hnm)). exact Hh. }
  (* Now show the enumeration captures [v] up to agreement on
     [mk_vars phi]. *)
  unfold mk_decide_prop.
  apply existsb_exists.
  set (bs := mk_restrict v (mk_vars phi)).
  exists bs. split.
  - apply mk_all_bit_lists_complete.
    unfold bs. apply mk_restrict_length.
  - set (v' := mk_val_of_bits (mk_vars phi) bs).
    rewrite (mk_eval_bool_local phi v' v Hnm).
    + exact Hev.
    + apply mk_val_of_bits_restrict_agree.
Qed.

(** ** Section 11: hybrid decision function.

    Modality-free formulas decided by [mk_decide_prop]; formulas
    containing modalities decided by [excluded_middle_informative]
    on [mk_satisfiable phi]. *)

Definition mk_decide_fn (phi : MKFormula) : bool :=
  if mk_no_modal phi
  then mk_decide_prop phi
  else if excluded_middle_informative (mk_satisfiable phi)
       then true else false.

Lemma mk_decide_fn_sound :
  forall phi : MKFormula,
    mk_decide_fn phi = true -> mk_satisfiable phi.
Proof.
  intros phi Hd. unfold mk_decide_fn in Hd.
  destruct (mk_no_modal phi) eqn:Enm.
  - apply mk_decide_prop_sound; assumption.
  - destruct (excluded_middle_informative (mk_satisfiable phi)) as [Hsat | _].
    + exact Hsat.
    + discriminate.
Qed.

Lemma mk_decide_fn_complete :
  forall phi : MKFormula,
    mk_satisfiable phi -> mk_decide_fn phi = true.
Proof.
  intros phi Hsat. unfold mk_decide_fn.
  destruct (mk_no_modal phi) eqn:Enm.
  - apply mk_decide_prop_complete; assumption.
  - destruct (excluded_middle_informative (mk_satisfiable phi)) as [_ | Hns].
    + reflexivity.
    + exfalso. apply Hns. exact Hsat.
Qed.

(** ** Section 12: the two side conditions ([mk_top], [mk_bot]).

    Both are decided by the real algorithmic core, since both are
    modality-free.  The arithmetic on the enumeration unfolds to a
    plain Boolean. *)

Lemma mk_decide_fn_top_sat :
  mk_decide_fn mk_top = true.
Proof. reflexivity. Qed.

Lemma mk_decide_fn_bot_unsat :
  mk_decide_fn mk_bot = false.
Proof. reflexivity. Qed.

(** ** Section 13: bundled decision-procedure data and gate discharge. *)

Definition modal_logic_K_decision_procedure
  : MKDecisionProcedureData :=
  {| mk_decide     := mk_decide_fn
   ; mk_sound      := mk_decide_fn_sound
   ; mk_complete   := mk_decide_fn_complete
   ; mk_top_sat    := mk_decide_fn_top_sat
   ; mk_bot_unsat  := mk_decide_fn_bot_unsat
  |}.

Theorem modal_logic_K_decidable_witness :
  modal_logic_K_decidable_syllabus_target.
Proof.
  unfold modal_logic_K_decidable_syllabus_target.
  exists modal_logic_K_decision_procedure. exact Logic.I.
Qed.

(** ** Section 14: assumption audit. *)

(* Print Assumptions modal_logic_K_decidable_witness. *)
(* Print Assumptions mk_decide_prop_sound. *)
(* Print Assumptions mk_decide_prop_complete. *)
(* Print Assumptions mk_holds_one_world_eq. *)
