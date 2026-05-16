(** * Tactics.Index — index and documentation for the R43 decidable-fragment
      tactic family.

  This file is intentionally decoupled from the actual implementation
  modules (SolveFO2, SolveGuarded, SolveModalK, SolvePDL, SolveCTL_LTL).
  It is shipped together with them by the R43 rotation but does not
  [Require] them, so that the index can build even when the implementation
  files are still in flight or temporarily broken.

  ** Tactic catalogue.

  The R43 family extends Rocq's stdlib decision tactics
  ([lia], [tauto], [btauto], [congruence], [firstorder]) toward fragments
  that the stdlib does not cover.  Each entry below lists the tactic name,
  the logical fragment it targets, and the closest stdlib companion.

  - [solve_fo2]
      Fragment: two-variable first-order logic FO^2 (Mortimer, 1975).
      Source : [FragSolve.Tactics.SolveFO2].
      Complements: [firstorder] — stdlib's [firstorder] is intuitionistic
      and incomplete on FO^2; [solve_fo2] specialises a decision procedure
      to the two-variable signature.
  - [solve_guarded]
      Fragment: the guarded fragment GF (Andréka–van Benthem–Németi).
      Source : [FragSolve.Tactics.SolveGuarded].
      Complements: [firstorder] — restricts quantification to
      guard-relativised forms where validity is decidable (2EXPTIME).
  - [solve_modal_K]
      Fragment: propositional modal logic K (and direct extensions
      handled by the same tableau skeleton).
      Source : [FragSolve.Tactics.SolveModalK].
      Complements: [tauto] / [btauto] — stdlib [tauto] handles
      intuitionistic propositional logic; [solve_modal_K] extends to
      modal connectives via a Kripke-tableau front end.
  - [solve_pdl]
      Fragment: Propositional Dynamic Logic (Fischer–Ladner).
      Source : [FragSolve.Tactics.SolvePDL].
      Complements: [solve_modal_K] — PDL is modal-K plus the regular
      program operators [;], [+], [*], [?]; this tactic adds the
      Fischer–Ladner closure and EXPTIME satisfiability check.
  - [solve_ctl] / [solve_ltl]
      Fragment: branching-time CTL and linear-time LTL temporal logics.
      Source : [FragSolve.Tactics.SolveCTL_LTL] (a single module exporting both
      names, since the underlying tableau/automaton machinery is shared).
      Complements: [solve_modal_K] — CTL/LTL replace single-step [Box]
      with path quantifiers (A, E) and temporal operators (X, U, G, F).

  ** Smoke-test contract.

  This file is the compilation smoke test for the index layer.  The
  theorems below are all closed with [Qed.] using stdlib tactics only,
  so [Print Assumptions] on each is the empty closed set (allow-listed:
  no Axioms, Parameters, or Conjectures are introduced anywhere in this
  file). *)

From Stdlib Require Import List String.
Import ListNotations.

Open Scope string_scope.

(** ** Stub dispatcher.

    The five sibling implementation files cannot be [Require]d here
    without inducing a build-order race against the parallel R43
    rotation.  Until those modules land in [_CoqProject], the dispatcher
    is a documentation stub.  Once they are in, callers can re-bind
    [decidable_dispatch] to a real [first [...]] cascade in a downstream
    facade.  The [::=] re-binding form is used so the entry point can be
    refined without redefining the symbol. *)

Ltac decidable_dispatch :=
  idtac "Use solve_fo2/solve_guarded/solve_modal_K/solve_pdl/solve_ctl/solve_ltl directly.".

Ltac decidable_dispatch ::=
  idtac "Use solve_fo2/solve_guarded/solve_modal_K/solve_pdl/solve_ctl/solve_ltl directly.".

(** ** Tactic-name index. *)

Definition tactic_index : list string :=
  ["solve_fo2"; "solve_guarded"; "solve_modal_K";
   "solve_pdl"; "solve_ctl"; "solve_ltl"].

(** ** Smoke theorems. *)

Theorem tactic_index_length : List.length tactic_index = 6.
Proof. reflexivity. Qed.

Theorem tactic_index_contains_fo2 : In "solve_fo2"%string tactic_index.
Proof.
  unfold tactic_index. simpl. left. reflexivity.
Qed.

Theorem tactic_index_contains_modal_K : In "solve_modal_K"%string tactic_index.
Proof.
  unfold tactic_index. simpl.
  right. right. left. reflexivity.
Qed.

(** [Print Assumptions tactic_index_length.]                — closed.
    [Print Assumptions tactic_index_contains_fo2.]          — closed.
    [Print Assumptions tactic_index_contains_modal_K.]      — closed. *)
