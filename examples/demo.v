(** * demo.v — standalone smoke test for [solve_fo2].

    Builds a fresh two-variable first-order formula (one not appearing
    anywhere else in this library) and discharges its gate-level
    satisfiability obligation with a single [solve_fo2] invocation.
    Modeled on the original [tactic_demo.v] from the FragSolve
    development. *)

From FragSolve.Witness Require Import CourseTheoremNames TwoVariableFOWitness.
From FragSolve.Tactics Require Import SolveFO2.
Import TwoVariableFO.

(** A fresh FO^2 query: an existential conjunction with a top
    disjunct, never written before in this codebase. *)
Definition demo_fresh_formula : FO2Formula :=
  fo2f_or
    (fo2f_ex0 (fo2f_and (fo2f_atom (fo2_rel 0 true true)) fo2f_top))
    fo2f_bot.

Example demo_solve_fo2_fresh :
  fo2_satisfiable (fo2_query_of_formula demo_fresh_formula).
Proof.
  solve_fo2.
Qed.

Print Assumptions demo_solve_fo2_fresh.
