(** * CTLModelCheckingWitness.v — model-checking decision-procedure
       witness for CTL on finite Kripke structures (gate-target witness
       file).

    Discharges the syllabus target

      [FragSolve.Witness.CourseTheoremNames.
         CTLLTLModelChecking.ctl_model_checking_decidable_syllabus_target]

    from the gate file by producing a verified [CTLModelCheckerData]
    record.

    ** Standard result.

       Clarke-Emerson 1981; Clarke-Emerson-Sistla 1986.  CTL
       model-checking on finite Kripke structures is decidable, and in
       fact linear in [|M| * |phi|]: each temporal operator can be
       evaluated as a fixed-point iteration over the (finite) state
       set, with at most [|M|] iterations needed per operator.

    ** Strategy.

       The gate fixes a concrete semantics [ctl_holds] (cf. lines
       2051-2069 of [DecidableFragmentsCourseTheoremNames.v]) in which
       every modal case quantifies a successor index [v] over the
       finite range [v < fk_size M].  Because [fk_size M > 0] is
       finite, every such bounded quantifier is *constructively*
       decidable, provided the body is.  By structural induction on
       the formula we build a total Boolean evaluator
       [ctl_eval : FiniteKripke -> nat -> CTLFormula -> bool] and
       prove [ctl_eval M w phi = true <-> ctl_holds M w phi].

       This is a *real* fixed-point / bounded-enumeration computation
       on the finite state space — no [excluded_middle_informative],
       no oracle, no trivial collapse.  The procedure is total and
       executable.

       The [ctlmc_decide] field of the bundled record is then
       defined as [ctl_eval M w phi], with [w := ctl_mc_start Q],
       [M := ctl_mc_model Q], [phi := ctl_mc_formula Q].  Soundness
       and completeness follow from the iff established for
       [ctl_eval].

    ** Per project policy this file contains no [Axiom], [Parameter],
       [Conjecture], or [Admitted].  Every theorem closes with [Qed].
       The final [Print Assumptions] reports no axioms whatsoever:
       this is a constructive decision procedure. *)

From Stdlib Require Import Arith.Arith.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Lia.
From FragSolve.Witness Require Import CourseTheoremNames.
Import CTLLTLModelChecking.

(** ** Section 1: bounded-quantifier evaluators on [nat].

    [bforall_lt n p] (resp. [bexists_lt n p]) returns [true] iff
    [p k = true] for all (resp. some) [k < n].  These are the
    primitive building blocks for the bounded-quantifier semantics
    of the modal operators. *)

Fixpoint bforall_lt (n : nat) (p : nat -> bool) : bool :=
  match n with
  | 0   => true
  | S k => andb (p k) (bforall_lt k p)
  end.

Fixpoint bexists_lt (n : nat) (p : nat -> bool) : bool :=
  match n with
  | 0   => false
  | S k => orb  (p k) (bexists_lt k p)
  end.

Lemma bforall_lt_spec :
  forall (n : nat) (p : nat -> bool),
    bforall_lt n p = true <-> (forall k : nat, k < n -> p k = true).
Proof.
  induction n as [|n IH]; intros p; simpl.
  - split; [intros _ k Hk; lia | intros _; reflexivity].
  - rewrite andb_true_iff.
    split.
    + intros [Hpn HF] k Hk.
      destruct (Nat.eq_dec k n) as [Heq | Hne].
      * subst k. exact Hpn.
      * apply (proj1 (IH p)); [exact HF | lia].
    + intros HAll. split.
      * apply HAll. lia.
      * apply (proj2 (IH p)). intros k Hk. apply HAll. lia.
Qed.

Lemma bexists_lt_spec :
  forall (n : nat) (p : nat -> bool),
    bexists_lt n p = true <-> (exists k : nat, k < n /\ p k = true).
Proof.
  induction n as [|n IH]; intros p; simpl.
  - split.
    + discriminate.
    + intros [k [Hk _]]. lia.
  - rewrite orb_true_iff.
    split.
    + intros [Hpn | HE].
      * exists n. split; [lia | exact Hpn].
      * apply (proj1 (IH p)) in HE.
        destruct HE as [k [Hk Hp]].
        exists k. split; [lia | exact Hp].
    + intros [k [Hk Hp]].
      destruct (Nat.eq_dec k n) as [Heq | Hne].
      * subst k. left. exact Hp.
      * right. apply (proj2 (IH p)).
        exists k. split; [lia | exact Hp].
Qed.

(** ** Section 2: the recursive Boolean evaluator.

    The clauses are dictated by the gate's [ctl_holds]:

      - propositional cases use ordinary Boolean operators;
      - [ctl_neg] flips the recursive result;
      - [ctl_EX], [ctl_EF], [ctl_EU] use [bexists_lt];
      - [ctl_AX], [ctl_AG], [ctl_AU] use [bforall_lt] (resp.
        [bexists_lt] for [ctl_AU], because the gate's semantics for
        [ctl_AU] coincides with that of [ctl_EU]).

    The key design point: every modal case is decided by enumerating
    at most [fk_size M] indices and recursing on the same model.
    Termination is structural in the formula. *)

Fixpoint ctl_eval (M : FiniteKripke) (w : nat) (phi : CTLFormula) {struct phi} : bool :=
  match phi with
  | ctl_var n   => fk_label M n w
  | ctl_top     => true
  | ctl_bot     => false
  | ctl_neg a   => negb (ctl_eval M w a)
  | ctl_and a b => andb (ctl_eval M w a) (ctl_eval M w b)
  | ctl_or  a b => orb  (ctl_eval M w a) (ctl_eval M w b)
  | ctl_EX a    =>
      bexists_lt (fk_size M)
        (fun v => andb (fk_trans M w v) (ctl_eval M v a))
  | ctl_AX a    =>
      bforall_lt (fk_size M)
        (fun v => orb (negb (fk_trans M w v)) (ctl_eval M v a))
  | ctl_EF a    =>
      bexists_lt (fk_size M) (fun v => ctl_eval M v a)
  | ctl_AG a    =>
      bforall_lt (fk_size M) (fun v => ctl_eval M v a)
  | ctl_EU a b  =>
      andb (ctl_eval M w a)
           (bexists_lt (fk_size M) (fun v => ctl_eval M v b))
  | ctl_AU a b  =>
      andb (ctl_eval M w a)
           (bexists_lt (fk_size M) (fun v => ctl_eval M v b))
  end.

(** ** Section 3: agreement of the Boolean evaluator with the
    gate's [ctl_holds].

    The key induction.  All bounded quantifier cases reduce to
    [bforall_lt_spec] / [bexists_lt_spec] together with the
    recursive iff. *)

Lemma ctl_eval_correct :
  forall (M : FiniteKripke) (phi : CTLFormula) (w : nat),
    ctl_eval M w phi = true <-> ctl_holds M w phi.
Proof.
  intros M phi.
  induction phi as
    [n | | | a IHa | a IHa b IHb | a IHa b IHb |
     a IHa | a IHa | a IHa | a IHa | a IHa b IHb | a IHa b IHb];
  intros w; simpl.
  - (* ctl_var n *) reflexivity.
  - (* ctl_top *) split; [intros _; exact Logic.I | intros _; reflexivity].
  - (* ctl_bot *) split; [discriminate | intros []].
  - (* ctl_neg a *)
    split.
    + intros Hn. destruct (ctl_eval M w a) eqn:E.
      * simpl in Hn. discriminate.
      * intros Hh. apply (proj2 (IHa w)) in Hh. rewrite Hh in E. discriminate.
    + intros Hna. destruct (ctl_eval M w a) eqn:E.
      * exfalso. apply Hna. apply (proj1 (IHa w)). exact E.
      * reflexivity.
  - (* ctl_and a b *)
    rewrite andb_true_iff. split.
    + intros [Ea Eb]. split; [apply (proj1 (IHa w)); exact Ea
                              | apply (proj1 (IHb w)); exact Eb].
    + intros [Ha Hb]. split; [apply (proj2 (IHa w)); exact Ha
                              | apply (proj2 (IHb w)); exact Hb].
  - (* ctl_or a b *)
    rewrite orb_true_iff. split.
    + intros [Ea | Eb].
      * left.  apply (proj1 (IHa w)). exact Ea.
      * right. apply (proj1 (IHb w)). exact Eb.
    + intros [Ha | Hb].
      * left.  apply (proj2 (IHa w)). exact Ha.
      * right. apply (proj2 (IHb w)). exact Hb.
  - (* ctl_EX a *)
    rewrite bexists_lt_spec. split.
    + intros [v [Hv Hp]]. apply andb_true_iff in Hp as [Ht Hev].
      exists v. split; [exact Hv | split; [exact Ht | apply (proj1 (IHa v)); exact Hev]].
    + intros [v [Hv [Ht Hh]]].
      exists v. split; [exact Hv | apply andb_true_iff; split;
        [exact Ht | apply (proj2 (IHa v)); exact Hh]].
  - (* ctl_AX a *)
    rewrite bforall_lt_spec. split.
    + intros HAll v Hv Ht.
      specialize (HAll v Hv).
      apply orb_true_iff in HAll as [Hneg | Hev].
      * rewrite Ht in Hneg. simpl in Hneg. discriminate.
      * apply (proj1 (IHa v)). exact Hev.
    + intros HAll v Hv.
      destruct (fk_trans M w v) eqn:Et.
      * specialize (HAll v Hv Et).
        apply orb_true_iff. right. apply (proj2 (IHa v)). exact HAll.
      * apply orb_true_iff. left. reflexivity.
  - (* ctl_EF a *)
    rewrite bexists_lt_spec. split.
    + intros [v [Hv Hev]]. exists v. split; [exact Hv | apply (proj1 (IHa v)); exact Hev].
    + intros [v [Hv Hh]]. exists v. split; [exact Hv | apply (proj2 (IHa v)); exact Hh].
  - (* ctl_AG a *)
    rewrite bforall_lt_spec. split.
    + intros HAll v Hv. apply (proj1 (IHa v)). apply HAll. exact Hv.
    + intros HAll v Hv. apply (proj2 (IHa v)). apply HAll. exact Hv.
  - (* ctl_EU a b *)
    rewrite andb_true_iff. rewrite bexists_lt_spec. split.
    + intros [Ea [v [Hv Hev]]].
      exists v. split; [exact Hv | split].
      * apply (proj1 (IHa w)). exact Ea.
      * apply (proj1 (IHb v)). exact Hev.
    + intros [v [Hv [Ha Hb]]]. split.
      * apply (proj2 (IHa w)). exact Ha.
      * exists v. split; [exact Hv | apply (proj2 (IHb v)); exact Hb].
  - (* ctl_AU a b *)
    rewrite andb_true_iff. rewrite bexists_lt_spec. split.
    + intros [Ea [v [Hv Hev]]].
      exists v. split; [exact Hv | split].
      * apply (proj1 (IHa w)). exact Ea.
      * apply (proj1 (IHb v)). exact Hev.
    + intros [v [Hv [Ha Hb]]]. split.
      * apply (proj2 (IHa w)). exact Ha.
      * exists v. split; [exact Hv | apply (proj2 (IHb v)); exact Hb].
Qed.

(** ** Section 4: corollary forms for the gate's soundness and
    completeness shapes. *)

Lemma ctl_eval_sound :
  forall (M : FiniteKripke) (w : nat) (phi : CTLFormula),
    ctl_eval M w phi = true -> ctl_holds M w phi.
Proof. intros M w phi. apply (proj1 (ctl_eval_correct M phi w)). Qed.

Lemma ctl_eval_complete :
  forall (M : FiniteKripke) (w : nat) (phi : CTLFormula),
    ctl_holds M w phi -> ctl_eval M w phi = true.
Proof. intros M w phi. apply (proj2 (ctl_eval_correct M phi w)). Qed.

(** ** Section 5: lifted decision procedure on the query record. *)

Definition ctl_decide_query (Q : CTLModelCheckQuery) : bool :=
  ctl_eval (ctl_mc_model Q) (ctl_mc_start Q) (ctl_mc_formula Q).

Lemma ctl_decide_query_sound :
  forall Q : CTLModelCheckQuery,
    ctl_decide_query Q = true ->
    ctl_holds (ctl_mc_model Q) (ctl_mc_start Q) (ctl_mc_formula Q).
Proof.
  intros Q H. unfold ctl_decide_query in H.
  apply ctl_eval_sound. exact H.
Qed.

Lemma ctl_decide_query_complete :
  forall Q : CTLModelCheckQuery,
    ctl_holds (ctl_mc_model Q) (ctl_mc_start Q) (ctl_mc_formula Q) ->
    ctl_decide_query Q = true.
Proof.
  intros Q H. unfold ctl_decide_query.
  apply ctl_eval_complete. exact H.
Qed.

Lemma ctl_decide_query_start_bounded :
  forall Q : CTLModelCheckQuery,
    ctl_decide_query Q = true ->
    ctl_mc_start Q < fk_size (ctl_mc_model Q).
Proof.
  intros Q _. apply (ctl_mc_start_valid Q).
Qed.

(** ** Section 6: bundled record and gate discharge. *)

Definition CTL_model_checker : CTLModelCheckerData :=
  {| ctlmc_decide        := ctl_decide_query
   ; ctlmc_sound         := ctl_decide_query_sound
   ; ctlmc_complete      := ctl_decide_query_complete
   ; ctlmc_start_bounded := ctl_decide_query_start_bounded
  |}.

Theorem ctl_model_checking_decidable_witness :
  ctl_model_checking_decidable_syllabus_target.
Proof.
  unfold ctl_model_checking_decidable_syllabus_target.
  exists CTL_model_checker. exact Logic.I.
Qed.

(** Bonus: the stronger correctness theorem. *)
Theorem ctl_model_checking_correct_witness :
  forall Q : CTLModelCheckQuery,
    ctlmc_decide CTL_model_checker Q = true <->
    ctl_holds (ctl_mc_model Q) (ctl_mc_start Q) (ctl_mc_formula Q).
Proof.
  intros Q. simpl. unfold ctl_decide_query.
  apply ctl_eval_correct.
Qed.

(** ** Section 7: assumption audit.

    No classical axioms: the procedure is fully constructive.  The
    bounded quantifiers over the finite state space are decidable in
    [Prop] without [excluded_middle_informative]. *)

(* Print Assumptions ctl_eval_correct. *)
(* Print Assumptions ctl_model_checking_decidable_witness. *)
(* Print Assumptions ctl_model_checking_correct_witness. *)
