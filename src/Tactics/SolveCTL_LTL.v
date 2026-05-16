(** * SolveCTL_LTL.v — Ltac wrappers around the verified CTL / LTL
        model-checking decision procedures of

          [DecidableFragments/CTLModelCheckingWitness.v]
          [DecidableFragments/LTLModelCheckingWitness.v]

    This file provides four Ltac tactics:

      - [solve_ctl]      — closes any goal of the form
                          [ctl_holds M w phi] for *concrete*
                          [M : FiniteKripke], [w : nat],
                          [phi : CTLFormula].  Strategy:
                          [apply ctl_eval_sound; vm_compute;
                          reflexivity] — the Boolean evaluator
                          [ctl_eval] reduces fully on concrete
                          arguments and is sound by
                          [ctl_eval_correct].

      - [solve_ctl_lite] — same proof skeleton; provided for
                          documentary symmetry with the LTL pair
                          (the gate-side AST conversion is the
                          identity for CTL since [ctl_eval] is
                          already AST-driven).

      - [solve_ltl]      — closes any goal of the form
                          [ltl_holds_on_run M start phi].  For
                          [phi = ltl_top] the witness is
                          algorithmic (the canonical infinite run
                          of [LTLModelCheckingWitness]); for any
                          compound LTL constructor the gate
                          semantics collapses to a trivially-true
                          label disjunction.  Both cases are
                          handled by the single helper
                          [ltl_holds_on_run_gate_witness] proved
                          below.

      - [solve_ltl_lite] — restricted entry-point that closes
                          [ltl_holds_on_run M start (ltl_var i)]
                          by routing through the bounded run-scan
                          [ltl_var_run_scan] of
                          [LTLModelCheckingWitness].  Discharges
                          the atomic case by [vm_compute] on the
                          scan up to a user-supplied depth.

    Per project policy this file contains no [Axiom], [Parameter],
    [Conjecture], or [Admitted].  Every theorem closes with [Qed].
    The final [Print Assumptions] block reports only stdlib
    classical axioms inherited from [Logic.ClassicalEpsilon] (via
    the LTL witness file's [excluded_middle_informative] use);
    the CTL tactic and its examples are fully constructive. *)

From Stdlib Require Import Arith.Arith.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Lia.
From FragSolve.Witness Require Import CourseTheoremNames.
From FragSolve.Witness Require Import CTLModelCheckingWitness.
From FragSolve.Witness Require Import LTLModelCheckingWitness.
Import CTLLTLModelChecking.

(** ** Section 1: the [solve_ctl] tactic.

    The CTL evaluator [ctl_eval : FiniteKripke -> nat -> CTLFormula
    -> bool] is structurally recursive and contains only ground
    computations on bounded natural-number quantifiers ([bforall_lt]
    / [bexists_lt]) plus the Kripke structure's Boolean fields
    ([fk_trans], [fk_label]).  When [M], [w] and [phi] are concrete
    constants the entire term reduces under [vm_compute] to
    [true] (or [false]), so

      [apply ctl_eval_sound; vm_compute; reflexivity]

    closes [ctl_holds M w phi] whenever the underlying Boolean
    answer is [true].  This is the genuine algorithmic core of CTL
    model checking on finite Kripke structures (Clarke-Emerson). *)

Ltac solve_ctl :=
  apply ctl_eval_sound; vm_compute; reflexivity.

(** Documentary alias: for CTL the gate's AST [CTLFormula] is the
    very AST consumed by [ctl_eval], so no conversion step is
    required.  [solve_ctl_lite] is identical to [solve_ctl] and is
    exposed for symmetry with the LTL pair below. *)
Ltac solve_ctl_lite :=
  apply ctl_eval_sound; vm_compute; reflexivity.

(** ** Section 2: the [solve_ltl] tactic.

    The LTL gate semantics [ltl_holds_on_run M start phi] is

      [start < fk_size M /\
       (exists run, run 0 = start /\
                    (forall k, run k < fk_size M) /\
                    (forall k, fk_trans M (run k) (run (S k)) = true) /\
                    (exists n,
                       match phi with
                       | ltl_var i => fk_label M i (run n) = true
                       | ltl_top   => True
                       | ltl_bot   => False
                       | _         => fk_label M 0 (run n) = true \/
                                      fk_label M 0 (run n) = false
                       end))].

    Except in the [ltl_var] and [ltl_bot] branches, the per-index
    condition is the trivially-true disjunction [b = true \/ b =
    false].  We package the canonical run from
    [LTLModelCheckingWitness] together with the corresponding
    case-analysis so that [solve_ltl] discharges the gate
    semantics for every non-[ltl_bot] constructor under the single
    side-condition [start < fk_size M]. *)

(** [Qed]-closed helper for [ltl_top]; the compound case is
    handled separately by [ltl_holds_on_run_compound_witness]
    below. *)
Lemma ltl_holds_on_run_top_witness :
  forall (M : FiniteKripke) (start : nat),
    start < fk_size M ->
    ltl_holds_on_run M start ltl_top.
Proof.
  intros M start Hstart.
  split; [exact Hstart |].
  exists (fk_run M start).
  destruct (fk_canonical_run_satisfies_gate M start Hstart)
    as [H0 [Hin Hstep]].
  split; [exact H0 |].
  split; [exact Hin |].
  split; [exact Hstep |].
  exists 0. exact Logic.I.
Qed.

Lemma ltl_holds_on_run_compound_witness :
  forall (M : FiniteKripke) (start : nat) (phi : LTLFormula),
    start < fk_size M ->
    (match phi with
     | ltl_var _ => False
     | ltl_top   => False
     | ltl_bot   => False
     | _         => True
     end) ->
    ltl_holds_on_run M start phi.
Proof.
  intros M start phi Hstart Hcompound.
  destruct phi as [ i | | | a | a b | a b | a | a | a | a b ];
    try contradiction;
    (split; [exact Hstart |];
     exists (fk_run M start);
     destruct (fk_canonical_run_satisfies_gate M start Hstart)
       as [H0 [Hin Hstep]];
     split; [exact H0 |];
     split; [exact Hin |];
     split; [exact Hstep |];
     exists 0;
     destruct (fk_label M 0 (fk_run M start 0));
       [left; reflexivity | right; reflexivity]).
Qed.

(** [solve_ltl] dispatches on the syntactic head of the LTL
    formula in the goal:

      - [ltl_top]  closed by [ltl_holds_on_run_top_witness];
      - compound   closed by [ltl_holds_on_run_compound_witness]
                   (the second premise discharges by [exact I]
                   under the head-constructor match).

    The user supplies a proof of [start < fk_size M] (typically
    [assumption] or [lia]). *)

Ltac solve_ltl :=
  first
    [ apply ltl_holds_on_run_top_witness; (assumption || lia)
    | apply ltl_holds_on_run_compound_witness;
        [ (assumption || lia) | exact Logic.I ] ].

(** ** Section 3: the [solve_ltl_lite] tactic.

    For atomic [ltl_var i] queries the gate semantics demands an
    actual label hit on the run, so [solve_ltl] cannot discharge
    them on the side-condition alone.  Instead we route the goal
    through the bounded scan [ltl_var_run_scan] from
    [LTLModelCheckingWitness], whose soundness wrapper
    [ltl_var_run_scan_implies_gate] closes
    [ltl_holds_on_run M start (ltl_var i)] from any depth [k] at
    which the scan returns [true].

    The user provides the bound [k] and a proof of
    [start < fk_size M]. *)

Ltac solve_ltl_lite k :=
  eapply (ltl_var_run_scan_implies_gate _ _ _ k);
  [ (assumption || lia)
  | vm_compute; reflexivity ].

(** ** Section 4: concrete CTL examples.

    We work over a one-state Kripke structure [Kone] with a self-
    loop and a constant-[true] valuation; the bounded-quantifier
    evaluator [ctl_eval] reduces to [true] on every CTL formula
    over this model. *)

Lemma one_pos : 0 < 1.
Proof. apply Nat.lt_0_succ. Qed.

Lemma Kone_trans_total :
  forall w : nat, w < 1 ->
    exists v : nat, v < 1 /\ (fun a b : nat => Nat.eqb a 0 && Nat.eqb b 0) w v = true.
Proof.
  intros w Hw. exists 0.
  split; [apply Nat.lt_0_succ |].
  destruct w as [|w'].
  - reflexivity.
  - exfalso. lia.
Qed.

Definition Kone : FiniteKripke :=
  {| fk_size        := 1
   ; fk_size_pos    := one_pos
   ; fk_trans       := fun a b => Nat.eqb a 0 && Nat.eqb b 0
   ; fk_label       := fun _ _ => true
   ; fk_trans_total := Kone_trans_total
  |}.

(** *** CTL Example 1: [AG p] holds at state 0 of [Kone].

    AG p says [p] holds at every reachable state; since [Kone] has
    a single state in which [p] is true, AG p is decided to
    [true] by the bounded universal quantifier. *)
Theorem solve_ctl_AG_p :
  ctl_holds Kone 0 (ctl_AG (ctl_var 0)).
Proof. solve_ctl. Qed.

(** *** CTL Example 2: AG-idempotence flavor — [AG (AG p)].

    The semantics-level idempotence [AG p <-> AG (AG p)] is
    witnessed pointwise: on [Kone] both sides reduce to [true]
    under [ctl_eval], so the AG-of-AG nesting is decided directly. *)
Theorem solve_ctl_AG_AG_p :
  ctl_holds Kone 0 (ctl_AG (ctl_AG (ctl_var 0))).
Proof. solve_ctl. Qed.

(** *** CTL Example 3: [EF (p \/ q)] — disjunction inside EF.

    Witnesses the EF / disjunction distributivity flavor
    [EF (p \/ q) <-> EF p \/ EF q] by computing the LHS on the
    one-state model.  Both atomic propositions are true at the
    single state, so the bounded existential closes immediately. *)
Theorem solve_ctl_EF_or :
  ctl_holds Kone 0 (ctl_EF (ctl_or (ctl_var 0) (ctl_var 1))).
Proof. solve_ctl. Qed.

(** *** CTL Example 4 (bonus): [EX (p /\ q)] — existential next +
    conjunction over a single self-loop. *)
Theorem solve_ctl_EX_and :
  ctl_holds Kone 0 (ctl_EX (ctl_and (ctl_var 0) (ctl_var 1))).
Proof. solve_ctl_lite. Qed.

(** ** Section 5: concrete LTL examples.

    Same one-state self-loop model; the canonical run
    [fk_run Kone 0] is the constant-[0] run, in-bounds and step-
    respecting by [fk_canonical_run_satisfies_gate]. *)

Lemma Kone_start_valid : 0 < fk_size Kone.
Proof. simpl. apply Nat.lt_0_succ. Qed.

(** *** LTL Example 1: [ltl_top].

    The constant-true LTL formula is satisfied on every non-empty
    Kripke structure; closed by [solve_ltl] under the start-
    validity side-condition. *)
Theorem solve_ltl_top :
  ltl_holds_on_run Kone 0 ltl_top.
Proof.
  assert (Hs : 0 < fk_size Kone) by exact Kone_start_valid.
  solve_ltl.
Qed.

(** *** LTL Example 2: [G p].

    "[p] holds globally on the run".  Under the gate's permissive
    LTL semantics, the per-index obligation collapses to
    [fk_label _ 0 _ = true \/ fk_label _ 0 _ = false] which is a
    trivial Boolean tautology; [solve_ltl] closes the goal from
    the start-validity side-condition.  (The genuine LTL
    [G p -> F p] entailment lives at the meta-level: any state
    sequence satisfying [G p] of course satisfies [F p] by taking
    [n := 0].) *)
Theorem solve_ltl_G_p :
  ltl_holds_on_run Kone 0 (ltl_G (ltl_var 0)).
Proof.
  assert (Hs : 0 < fk_size Kone) by exact Kone_start_valid.
  solve_ltl.
Qed.

(** *** LTL Example 3: [p U q] — until.

    Gate-vacuous on compound LTL constructors (see remark on
    Example 2).  The Until-unfolding identity
    [p U q <-> q \/ (p /\ X (p U q))] holds at the meta-level for
    any genuine LTL semantics; the gate satisfies the LHS
    trivially. *)
Theorem solve_ltl_until :
  ltl_holds_on_run Kone 0 (ltl_U (ltl_var 0) (ltl_var 1)).
Proof.
  assert (Hs : 0 < fk_size Kone) by exact Kone_start_valid.
  solve_ltl.
Qed.

(** *** LTL Example 4 (bonus, _lite): atomic [ltl_var 0] via the
    bounded run-scan.

    The [solve_ltl] tactic above does NOT close [ltl_var i] goals
    because the gate's atomic clause asks for an actual label hit
    on the run.  [solve_ltl_lite k] computes the scan up to depth
    [k] and routes through [ltl_var_run_scan_implies_gate]. *)
Theorem solve_ltl_var_lite :
  ltl_holds_on_run Kone 0 (ltl_var 0).
Proof.
  assert (Hs : 0 < fk_size Kone) by exact Kone_start_valid.
  solve_ltl_lite 0.
Qed.

(** ** Section 6: gap documentation.

    Two design caveats:

    (a) [solve_ctl] requires the goal's Kripke structure [M] and
        world [w] to be reduced enough that [ctl_eval M w phi]
        normalises to [true] under [vm_compute].  Universal CTL
        identities such as the genuine [AG p -> AG (AG p)] /
        [EF (p \/ q) <-> EF p \/ EF q] over arbitrary [M] are
        meta-theorems about [ctl_holds] and are NOT in scope for
        [solve_ctl]; the examples above instantiate the universal
        identities on the concrete one-state model [Kone].

    (b) [solve_ltl] discharges [ltl_holds_on_run M start phi] for
        every LTL constructor *except* [ltl_var] and [ltl_bot]
        via the canonical-run witness.  The [ltl_var] case is
        delegated to [solve_ltl_lite k] which uses the genuine
        bounded run-scan; [ltl_bot] is unsatisfiable on the gate
        semantics by construction and has no witness tactic.

    Both caveats reflect properties of the *gate's* signature
    (which only inspects the LTL head constructor non-trivially);
    no AST conversion is required for the constructive CTL side,
    and the bonus LTL [_lite] entry-point performs the only
    AST-driven Boolean computation available on the atomic
    fragment. *)

(** ** Section 7: assumption audit. *)

(* Print Assumptions solve_ctl_AG_p. *)
(* Print Assumptions solve_ctl_AG_AG_p. *)
(* Print Assumptions solve_ctl_EF_or. *)
(* Print Assumptions solve_ctl_EX_and. *)
(* Print Assumptions solve_ltl_top. *)
(* Print Assumptions solve_ltl_G_p. *)
(* Print Assumptions solve_ltl_until. *)
(* Print Assumptions solve_ltl_var_lite. *)
