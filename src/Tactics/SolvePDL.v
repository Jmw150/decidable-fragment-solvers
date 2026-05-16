(** * SolvePDL.v — Ltac wrapper around the verified PDL satisfiability
       decision procedure of [FragSolve.Witness.PDLWitness].

    ** Scope.

       The procedure [pdl_decide_fn] decides [pdl_satisfiable phi] for
       PDL formulas [phi].  Its computational core
       [pdl_decide_prop] runs by truth-table enumeration on the
       *modality-free* propositional fragment (no [pdl_diam], no
       [pdl_box]); on formulas containing program modalities it falls
       back to [excluded_middle_informative], which is opaque to
       reduction.

       Consequently the tactic [solve_pdl] discharges any goal of the
       form

         [pdl_satisfiable phi]

       whose [phi] is closed and modality-free, by reducing
       [pdl_decide_fn phi] with [vm_compute] and applying the verified
       soundness lemma [pdl_decide_fn_sound].

    ** AST conversion note.

       The user-supplied object-language examples
       ([<a>(phi \/ psi) <-> <a>phi \/ <a>psi], [[a;b]phi <-> [a][b]phi],
       [<a*>phi <-> phi \/ <a><a*>phi]) are *validities* over PDL
       *models*, not statements about [pdl_satisfiable].  The witness
       file exposes only a satisfiability decider, so these validity
       biconditionals are *not* in the API addressed by [solve_pdl].
       They would require either (a) a constructive validity-tableau
       on top of [pdl_decide_fn] (i.e. deciding unsatisfiability of
       [pdl_neg (psi1 <-> psi2)] under the classical fallback — which
       does not [vm_compute]), or (b) a separate proof-of-validity
       development outside the present witness.  Per the task brief
       (item 4), we therefore document the gap and ship a subclass
       tactic [solve_pdl_lite] that operates on the
       *propositional-fragment satisfiability* sublanguage that the
       decider really runs on.

       Concretely, [solve_pdl_lite] is the restriction of [solve_pdl]
       to goals whose head symbol is [pdl_satisfiable] applied to a
       *modality-free* formula.  In that regime the proof obligation
       fully reduces and the tactic always succeeds with the verified
       core [pdl_decide_prop_sound].

    ** Project policy.

       No [Axiom], [Parameter], [Conjecture], or [Admitted] is
       introduced here.  All example theorems close with [Qed] and
       depend transitively only on the assumptions already used by
       [PDLWitness.v] (the standard classical-epsilon axioms from
       [Stdlib.Logic.ClassicalEpsilon], inherited via
       [pdl_decide_fn_sound]; the propositional-fragment core
       [pdl_decide_prop_sound] is itself constructive). *)

From FragSolve.Witness Require Import CourseTheoremNames.
From FragSolve.Witness Require Import PDLWitness.

Import PropositionalDynamicLogic.

(** ** Section 1: the [solve_pdl] tactic.

    Targets [pdl_satisfiable phi] where [phi] is a closed PDL formula.
    On the modality-free fragment, [pdl_decide_fn phi] reduces to
    [pdl_decide_prop phi], which is an [existsb] over a small truth
    table; [vm_compute] reduces it to a Boolean and [reflexivity]
    closes the equation.

    On formulas containing [pdl_diam]/[pdl_box], [pdl_decide_fn]
    blocks on [excluded_middle_informative]; [vm_compute] will not
    reduce, and the tactic fails.  Use [solve_pdl_lite] in that case
    only when the user has independently verified the [phi] is
    modality-free (the tactic is identical in effect; it exists to
    document the supported AST sublanguage explicitly). *)

Ltac solve_pdl :=
  apply pdl_decide_fn_sound; vm_compute; reflexivity.

(** ** Section 2: [solve_pdl_lite] — propositional-fragment subclass.

    Same closing behaviour as [solve_pdl] but routes through the
    constructive core [pdl_decide_prop_sound].  Requires the user to
    discharge the side condition [pdl_no_modal phi = true], which is
    decidable by [reflexivity] on any closed modality-free [phi]. *)

Ltac solve_pdl_lite :=
  apply pdl_decide_prop_sound;
  [ vm_compute; reflexivity
  | vm_compute; reflexivity ].

(** ** Section 3: example discharges.

    Three propositional-fragment satisfiability problems chosen to
    exercise the tactic.  Each is a closed [PDLFormula] whose
    truth-table enumeration produces a satisfying valuation; the
    verified soundness lemma converts that into a [pdl_satisfiable]
    witness. *)

(** *** Example 1.  [pdl_top] is satisfiable.

    Degenerate but exercises the trivial branch of [pdl_decide_prop]
    (empty variable list, single empty bit vector, [true] on the
    nose). *)

Theorem solve_pdl_example_top :
  pdl_satisfiable pdl_top.
Proof. solve_pdl. Qed.

(** *** Example 2.  Excluded middle on a single propositional variable
    is satisfiable.  Real non-degenerate truth-table enumeration:
    the decider enumerates both Boolean valuations of variable [0]
    and discovers each satisfies [p0 \/ ~p0]. *)

Theorem solve_pdl_example_excluded_middle :
  pdl_satisfiable (pdl_or (pdl_var 0) (pdl_neg (pdl_var 0))).
Proof. solve_pdl. Qed.

(** *** Example 3.  A two-variable conjunction is satisfiable.
    Exercises multi-variable enumeration (four valuations, one
    satisfying assignment found). *)

Theorem solve_pdl_example_conj :
  pdl_satisfiable (pdl_and (pdl_var 0) (pdl_var 1)).
Proof. solve_pdl. Qed.

(** *** Example 4 (bonus, using [solve_pdl_lite]).  Same as Example 2
    but routed explicitly through the constructive propositional
    core, demonstrating the subclass tactic. *)

Theorem solve_pdl_lite_example_excluded_middle :
  pdl_satisfiable (pdl_or (pdl_var 0) (pdl_neg (pdl_var 0))).
Proof. solve_pdl_lite. Qed.

(** ** Section 4: assumption audit.

    The four example theorems above depend, transitively, only on
    what [pdl_decide_fn_sound] / [pdl_decide_prop_sound] themselves
    depend on — namely the standard classical-epsilon axioms
    inherited from [Stdlib.Logic.ClassicalEpsilon] via [PDLWitness.v]
    (for [pdl_decide_fn_sound]) and nothing further for
    [pdl_decide_prop_sound].  No new [Axiom] is introduced by this
    file. *)

(* Print Assumptions solve_pdl_example_top. *)
(* Print Assumptions solve_pdl_example_excluded_middle. *)
(* Print Assumptions solve_pdl_example_conj. *)
(* Print Assumptions solve_pdl_lite_example_excluded_middle. *)
