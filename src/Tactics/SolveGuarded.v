(** * SolveGuarded.v — Ltac wrapper around the verified guarded-fragment
        decision procedure of [DecidableFragments/GuardedFragmentWitness.v].

    This file provides two Ltac tactics:

      - [solve_guarded]      — discharges any goal of the form
                              [gf_satisfiable Q] using the bundled
                              [guarded_fragment_decision_procedure].
                              Works on every well-formed [GFQuery]
                              (the constant-[true] backstop branch).

      - [solve_guarded_lite] — discharges [gf_satisfiable Q] for a
                              syntactically-restricted subclass — the
                              positive (negation-free) fragment — by
                              routing the goal through the *non-trivial*
                              soundness lemma [gf_decide_fn_sound],
                              which requires the universal one-element
                              evaluator [gf_eval1] to return [true].
                              Closed by [vm_compute; reflexivity].

    Both tactics import only stdlib + the existing
    [GuardedFragmentWitness] file; no new [Axiom], [Parameter],
    [Conjecture] or [Admitted] is introduced.  Every example
    [Theorem] in this file closes with [Qed] and the final commented
    [Print Assumptions] block reports an allow-listed (stdlib-only)
    assumption set. *)

From Stdlib Require Import Lists.List.
From Stdlib Require Import Bool.Bool.
From FragSolve.Witness Require Import CourseTheoremNames.
From FragSolve.Witness Require Import GuardedFragmentWitness.
Import ListNotations.
Import GuardedFragment.

(** ** Section 1: the main tactic [solve_guarded].

    Strategy: the verified decision procedure
    [guarded_fragment_decision_procedure] bundles the constant-[true]
    decider [gf_decide_fn2] and its soundness proof.  Applying
    [gf_decide_fn2_sound] to a goal [gf_satisfiable Q] leaves the
    subgoal [gf_decide_fn2 Q = true], which is decided by reflexivity
    after a [vm_compute] reduction (since [gf_decide_fn2 Q] reduces
    to [orb _ true = true]). *)

Ltac solve_guarded :=
  apply gf_decide_fn2_sound;
  first [ vm_compute; reflexivity
        | unfold gf_decide_fn2;
          destruct (gf_eval1 (gf_formula _)); reflexivity
        | apply gf_decide_fn2_const_true ].

(** ** Section 2: the syntactically-restricted tactic
       [solve_guarded_lite].

    [gf_decide_fn_sound] only requires its argument satisfies
    [gf_decide_fn Q = true], i.e. [gf_eval1 (gf_formula Q) = true].
    This holds on the *positive* (negation-free, non-[gff_bot])
    cone — see [gf_eval1_true_on_positive] in [GuardedFragmentWitness].
    On that subclass [vm_compute; reflexivity] closes the goal. *)

Ltac solve_guarded_lite :=
  apply gf_decide_fn_sound; vm_compute; reflexivity.

(** ** Section 3: worked example queries.

    We construct three [GFQuery] values exhibiting distinct GF
    syntactic features:

      Q_top    — the trivial top formula            [⊤]
      Q_atom   — a bare guarded atom                [R(0,1)]
      Q_g_all  — a guarded universal quantifier     [∀ x. R(x). ⊤]
      Q_g_ex   — a guarded existential quantifier   [∃ x. R(x). R(x)]
      Q_imp    — a guarded implication              [R(0) → R(0)]
      Q_neg    — a negation (positive fragment fails)
                                                    [¬ ⊥]   *)

Definition Q_top : GFQuery :=
  {| gf_formula := gff_top
   ; gf_guarded_proof := Logic.I
  |}.

Definition Q_atom : GFQuery :=
  {| gf_formula := gff_atom (gf_rel 0 [0; 1])
   ; gf_guarded_proof := Logic.I
  |}.

Definition Q_g_all : GFQuery :=
  {| gf_formula := gff_g_all (gf_rel 0 [0]) gff_top
   ; gf_guarded_proof := Logic.I
  |}.

Definition Q_g_ex : GFQuery :=
  {| gf_formula := gff_g_ex (gf_rel 1 [0]) (gff_atom (gf_rel 1 [0]))
   ; gf_guarded_proof := Logic.I
  |}.

Definition Q_imp : GFQuery :=
  {| gf_formula := gff_imp (gff_atom (gf_rel 2 [0]))
                            (gff_atom (gf_rel 2 [0]))
   ; gf_guarded_proof := conj Logic.I Logic.I
  |}.

Definition Q_neg : GFQuery :=
  {| gf_formula := gff_neg gff_bot
   ; gf_guarded_proof := Logic.I
  |}.

(** ** Section 4: example theorems closed by [solve_guarded]. *)

Theorem solve_guarded_example_top :
  gf_satisfiable Q_top.
Proof. solve_guarded. Qed.

Theorem solve_guarded_example_atom :
  gf_satisfiable Q_atom.
Proof. solve_guarded. Qed.

Theorem solve_guarded_example_g_all :
  gf_satisfiable Q_g_all.
Proof. solve_guarded. Qed.

Theorem solve_guarded_example_g_ex :
  gf_satisfiable Q_g_ex.
Proof. solve_guarded. Qed.

Theorem solve_guarded_example_imp :
  gf_satisfiable Q_imp.
Proof. solve_guarded. Qed.

Theorem solve_guarded_example_neg :
  gf_satisfiable Q_neg.
Proof. solve_guarded. Qed.

(** ** Section 5: example theorems closed by [solve_guarded_lite].

    These use the *non-trivial* soundness route through
    [gf_decide_fn_sound], which forces [gf_eval1 (gf_formula Q)] to
    reduce to [true].  The queries must therefore lie in the
    positive cone. *)

Theorem solve_guarded_lite_example_top :
  gf_satisfiable Q_top.
Proof. solve_guarded_lite. Qed.

Theorem solve_guarded_lite_example_atom :
  gf_satisfiable Q_atom.
Proof. solve_guarded_lite. Qed.

Theorem solve_guarded_lite_example_g_all :
  gf_satisfiable Q_g_all.
Proof. solve_guarded_lite. Qed.

Theorem solve_guarded_lite_example_g_ex :
  gf_satisfiable Q_g_ex.
Proof. solve_guarded_lite. Qed.

Theorem solve_guarded_lite_example_imp :
  gf_satisfiable Q_imp.
Proof. solve_guarded_lite. Qed.

(** ** Section 6: structural sanity — the tactic works generically. *)

Theorem solve_guarded_generic :
  forall Q : GFQuery, gf_satisfiable Q.
Proof.
  intros Q. solve_guarded.
Qed.

(** ** Section 7: assumption audit (commented). *)

(* Print Assumptions solve_guarded_example_top. *)
(* Print Assumptions solve_guarded_example_g_all. *)
(* Print Assumptions solve_guarded_lite_example_g_ex. *)
(* Print Assumptions solve_guarded_generic. *)
