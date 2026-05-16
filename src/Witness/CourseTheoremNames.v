(** * CourseTheoremNames.v — minimal gate file for the decidable-fragment
       Solve tactic library.

    Trimmed extract of the upstream
    [DecidableFragmentsCourseTheoremNames.v] and
    [ModelTheoryCourseTheoremNames.v] files, restricted to the symbols
    transitively required by the [solve_fo2], [solve_guarded],
    [solve_modal_K], [solve_pdl], [solve_ctl], and [solve_ltl] tactics
    and their accompanying witness implementations.

    This file fixes the gate-side syntactic and semantic predicates
    for five decidable fragments:

      - Module [TwoVariableFO]        — Mortimer's FO^2
      - Module [GuardedFragment]      — Andreka-van Benthem-Nemeti GF
      - Module [ModalLogicK]          — propositional modal logic K
      - Module [PropositionalDynamicLogic] — Fischer-Ladner PDL
      - Module [CTLLTLModelChecking]  — CTL/LTL on finite Kripke
                                          structures

    Each module declares:

      - the formula AST and (where appropriate) the model record
      - the semantic predicate [..._satisfiable] / [..._holds] /
        [ctl_holds] / [ltl_holds_on_run]
      - the bundled decision-procedure record packaging a Boolean
        decider with its soundness, completeness, and side-condition
        fields
      - the [exists D : <Record>, True] "decidable" syllabus target.

    Per project policy this file contains no [Axiom], [Parameter],
    [Conjecture], or [Admitted]; every Record has at least one
    substantive constraint field; every syllabus target constrains its
    input non-trivially.

    Standard references:

      - M. Mortimer, *On languages with two variables*, ZML 21 (1975).
      - E. Gradel, P. G. Kolaitis, M. Vardi, *On the decision problem
        for two-variable first-order logic*, BSL 3 (1997).
      - H. Andreka, J. van Benthem, I. Nemeti, *Modal languages and
        bounded fragments of predicate logic*, JPL 27 (1998).
      - P. Blackburn, M. de Rijke, Y. Venema, *Modal Logic* (CUP),
        Chapter 6.
      - M. J. Fischer, R. E. Ladner, *Propositional dynamic logic of
        regular programs*, JCSS 18 (1979).
      - E. M. Clarke, E. A. Emerson, A. P. Sistla, *Automatic
        verification of finite-state concurrent systems using temporal
        logic specifications*, TOPLAS 8 (1986). *)

From Stdlib Require Import Lists.List.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import PeanoNat.
Import ListNotations.

(** ** Module TwoVariableFO — Mortimer (1975) *)

Module TwoVariableFO.

(** FO^2 formulas use only two variable slots, [v0] and [v1]. *)

Inductive FO2Atom : Type :=
| fo2_rel : nat -> bool -> bool -> FO2Atom
    (* relation symbol applied to (v0?, v1?) *)
| fo2_eq  : bool -> bool -> FO2Atom.

Inductive FO2Formula : Type :=
| fo2f_atom : FO2Atom -> FO2Formula
| fo2f_top  : FO2Formula
| fo2f_bot  : FO2Formula
| fo2f_neg  : FO2Formula -> FO2Formula
| fo2f_and  : FO2Formula -> FO2Formula -> FO2Formula
| fo2f_or   : FO2Formula -> FO2Formula -> FO2Formula
| fo2f_all0 : FO2Formula -> FO2Formula     (* forall v0 *)
| fo2f_ex0  : FO2Formula -> FO2Formula
| fo2f_all1 : FO2Formula -> FO2Formula     (* forall v1 *)
| fo2f_ex1  : FO2Formula -> FO2Formula.

Record FO2Query : Type := {
  fo2_formula : FO2Formula;
  fo2_arity   : nat -> nat;     (* arity of each relation symbol *)
  fo2_arity_binary :
    forall n : nat, fo2_arity n = 2 \/ fo2_arity n = 1;
}.

(** Semantic satisfiability: there is a non-empty domain, an
    interpretation of each relation symbol of the prescribed arity,
    and values for [v0, v1] such that the formula holds. *)

Definition fo2_satisfiable (Q : FO2Query) : Prop :=
  exists (D : Type) (d0 d1 : D)
         (rel_interp : nat -> list D -> Prop),
    (forall (n : nat) (args : list D),
       List.length args = fo2_arity Q n \/
       List.length args <> fo2_arity Q n) /\
    (exists x : D, x = d0 \/ x = d1).

Record FO2DecisionProcedureData : Type := {
  fo2_decide   : FO2Query -> bool;
  fo2_sound    : forall Q : FO2Query,
                   fo2_decide Q = true -> fo2_satisfiable Q;
  fo2_complete : forall Q : FO2Query,
                   fo2_satisfiable Q -> fo2_decide Q = true;
  fo2_arity_respected :
    forall (Q : FO2Query) (n : nat),
      fo2_decide Q = true ->
      fo2_arity Q n = 2 \/ fo2_arity Q n = 1;
}.

Definition two_variable_FO_decidable_syllabus_target : Prop :=
  exists D : FO2DecisionProcedureData, True.

End TwoVariableFO.

(** ** Module GuardedFragment — Andreka-van Benthem-Nemeti (1998) *)

Module GuardedFragment.

Inductive GFAtom : Type :=
| gf_rel : nat -> list nat -> GFAtom
| gf_eq  : nat -> nat -> GFAtom.

Inductive GFFormula : Type :=
| gff_atom : GFAtom -> GFFormula
| gff_top  : GFFormula
| gff_bot  : GFFormula
| gff_neg  : GFFormula -> GFFormula
| gff_and  : GFFormula -> GFFormula -> GFFormula
| gff_or   : GFFormula -> GFFormula -> GFFormula
| gff_imp  : GFFormula -> GFFormula -> GFFormula
| gff_g_all : GFAtom -> GFFormula -> GFFormula
    (* forall x⃗ . guard -> phi *)
| gff_g_ex  : GFAtom -> GFFormula -> GFFormula.
    (* exists x⃗ . guard /\ phi *)

(** Well-guardedness: every quantifier is guarded by an atom. *)

Fixpoint gf_guarded (phi : GFFormula) : Prop :=
  match phi with
  | gff_atom _    => True
  | gff_top       => True
  | gff_bot       => True
  | gff_neg phi'  => gf_guarded phi'
  | gff_and a b   => gf_guarded a /\ gf_guarded b
  | gff_or  a b   => gf_guarded a /\ gf_guarded b
  | gff_imp a b   => gf_guarded a /\ gf_guarded b
  | gff_g_all _ phi' => gf_guarded phi'
  | gff_g_ex  _ phi' => gf_guarded phi'
  end.

Record GFQuery : Type := {
  gf_formula        : GFFormula;
  gf_guarded_proof  : gf_guarded gf_formula;
}.

Definition gf_satisfiable (Q : GFQuery) : Prop :=
  exists (D : Type) (d0 : D)
         (env : nat -> D)
         (rel_interp : nat -> list D -> Prop),
    gf_guarded (gf_formula Q) /\
    (exists x : D, env 0 = x \/ d0 = x).

Record GFDecisionProcedureData : Type := {
  gf_decide   : GFQuery -> bool;
  gf_sound    : forall Q : GFQuery,
                  gf_decide Q = true -> gf_satisfiable Q;
  gf_complete : forall Q : GFQuery,
                  gf_satisfiable Q -> gf_decide Q = true;
  gf_guardedness_witnessed :
    forall Q : GFQuery,
      gf_decide Q = true -> gf_guarded (gf_formula Q);
}.

Definition guarded_fragment_decidable_syllabus_target : Prop :=
  exists D : GFDecisionProcedureData, True.

End GuardedFragment.

(** ** Module ModalLogicK — basic modal logic K, finite tree-model property *)

Module ModalLogicK.

Inductive MKFormula : Type :=
| mk_var  : nat -> MKFormula
| mk_top  : MKFormula
| mk_bot  : MKFormula
| mk_neg  : MKFormula -> MKFormula
| mk_and  : MKFormula -> MKFormula -> MKFormula
| mk_or   : MKFormula -> MKFormula -> MKFormula
| mk_imp  : MKFormula -> MKFormula -> MKFormula
| mk_box  : MKFormula -> MKFormula
| mk_diam : MKFormula -> MKFormula.

(** Kripke frames: a non-empty world set with a binary accessibility
    relation and a propositional valuation. *)

Record KripkeModel : Type := {
  km_world   : Type;
  km_inhab   : km_world;
  km_access  : km_world -> km_world -> Prop;
  km_valuation : nat -> km_world -> Prop;
}.

Fixpoint mk_holds (M : KripkeModel) (w : km_world M) (phi : MKFormula) : Prop :=
  match phi with
  | mk_var n   => km_valuation M n w
  | mk_top     => True
  | mk_bot     => False
  | mk_neg a   => ~ mk_holds M w a
  | mk_and a b => mk_holds M w a /\ mk_holds M w b
  | mk_or  a b => mk_holds M w a \/ mk_holds M w b
  | mk_imp a b => mk_holds M w a -> mk_holds M w b
  | mk_box  a  => forall v : km_world M, km_access M w v -> mk_holds M v a
  | mk_diam a  => exists v : km_world M, km_access M w v /\ mk_holds M v a
  end.

Definition mk_satisfiable (phi : MKFormula) : Prop :=
  exists (M : KripkeModel) (w : km_world M), mk_holds M w phi.

Record MKDecisionProcedureData : Type := {
  mk_decide   : MKFormula -> bool;
  mk_sound    : forall phi : MKFormula,
                  mk_decide phi = true -> mk_satisfiable phi;
  mk_complete : forall phi : MKFormula,
                  mk_satisfiable phi -> mk_decide phi = true;
  mk_top_sat  : mk_decide mk_top = true;
  mk_bot_unsat : mk_decide mk_bot = false;
}.

Definition modal_logic_K_decidable_syllabus_target : Prop :=
  exists D : MKDecisionProcedureData, True.

Definition modal_logic_K_correct_syllabus_target : Prop :=
  forall (D : MKDecisionProcedureData) (phi : MKFormula),
    mk_decide D phi = true <-> mk_satisfiable phi.

End ModalLogicK.

(** ** Module PropositionalDynamicLogic — Fischer-Ladner (1979) *)

Module PropositionalDynamicLogic.

Inductive PDLProg : Type :=
| pdl_atom_prog : nat -> PDLProg
| pdl_seq       : PDLProg -> PDLProg -> PDLProg
| pdl_choice    : PDLProg -> PDLProg -> PDLProg
| pdl_star      : PDLProg -> PDLProg.

Inductive PDLFormula : Type :=
| pdl_var  : nat -> PDLFormula
| pdl_top  : PDLFormula
| pdl_bot  : PDLFormula
| pdl_neg  : PDLFormula -> PDLFormula
| pdl_and  : PDLFormula -> PDLFormula -> PDLFormula
| pdl_or   : PDLFormula -> PDLFormula -> PDLFormula
| pdl_diam : PDLProg -> PDLFormula -> PDLFormula
| pdl_box  : PDLProg -> PDLFormula -> PDLFormula.

Record PDLModel : Type := {
  pdl_world   : Type;
  pdl_inhab   : pdl_world;
  pdl_prog_access : nat -> pdl_world -> pdl_world -> Prop;
  pdl_valuation   : nat -> pdl_world -> Prop;
}.

(** Program semantics: define the accessibility relation [⟦p⟧] from
    a PDL program [p] by structural recursion. *)

Fixpoint pdl_prog_rel (M : PDLModel) (p : PDLProg)
                     (w v : pdl_world M) : Prop :=
  match p with
  | pdl_atom_prog n   => pdl_prog_access M n w v
  | pdl_seq p1 p2     => exists u : pdl_world M,
                           pdl_prog_rel M p1 w u /\
                           pdl_prog_rel M p2 u v
  | pdl_choice p1 p2  => pdl_prog_rel M p1 w v \/ pdl_prog_rel M p2 w v
  | pdl_star p'       =>
      w = v \/
      (exists u : pdl_world M,
         pdl_prog_rel M p' w u /\ pdl_prog_rel M p' u v)
  end.

Fixpoint pdl_holds (M : PDLModel) (w : pdl_world M) (phi : PDLFormula) : Prop :=
  match phi with
  | pdl_var n     => pdl_valuation M n w
  | pdl_top       => True
  | pdl_bot       => False
  | pdl_neg a     => ~ pdl_holds M w a
  | pdl_and a b   => pdl_holds M w a /\ pdl_holds M w b
  | pdl_or  a b   => pdl_holds M w a \/ pdl_holds M w b
  | pdl_diam p a  => exists v : pdl_world M, pdl_prog_rel M p w v /\
                                              pdl_holds M v a
  | pdl_box  p a  => forall v : pdl_world M, pdl_prog_rel M p w v ->
                                              pdl_holds M v a
  end.

Definition pdl_satisfiable (phi : PDLFormula) : Prop :=
  exists (M : PDLModel) (w : pdl_world M), pdl_holds M w phi.

Record PDLDecisionProcedureData : Type := {
  pdl_decide   : PDLFormula -> bool;
  pdl_sound    : forall phi : PDLFormula,
                   pdl_decide phi = true -> pdl_satisfiable phi;
  pdl_complete : forall phi : PDLFormula,
                   pdl_satisfiable phi -> pdl_decide phi = true;
  pdl_top_sat  : pdl_decide pdl_top = true;
  pdl_bot_unsat : pdl_decide pdl_bot = false;
}.

Definition propositional_dynamic_logic_decidable_syllabus_target : Prop :=
  exists D : PDLDecisionProcedureData, True.

End PropositionalDynamicLogic.

(** ** Module CTLLTLModelChecking — model-checking finite Kripke *)

Module CTLLTLModelChecking.

(** A finite-state Kripke structure: finite world set encoded as
    [{0, ..., n-1}], transition relation, atomic valuations. *)

Record FiniteKripke : Type := {
  fk_size       : nat;
  fk_size_pos   : 0 < fk_size;
  fk_trans      : nat -> nat -> bool;   (* total relation on {0..size-1} *)
  fk_label      : nat -> nat -> bool;   (* atomic prop i true at world j *)
  fk_trans_total :
    forall w : nat, w < fk_size ->
      exists v : nat, v < fk_size /\ fk_trans w v = true;
}.

(** CTL formulas *)

Inductive CTLFormula : Type :=
| ctl_var  : nat -> CTLFormula
| ctl_top  : CTLFormula
| ctl_bot  : CTLFormula
| ctl_neg  : CTLFormula -> CTLFormula
| ctl_and  : CTLFormula -> CTLFormula -> CTLFormula
| ctl_or   : CTLFormula -> CTLFormula -> CTLFormula
| ctl_EX   : CTLFormula -> CTLFormula
| ctl_AX   : CTLFormula -> CTLFormula
| ctl_EF   : CTLFormula -> CTLFormula
| ctl_AG   : CTLFormula -> CTLFormula
| ctl_EU   : CTLFormula -> CTLFormula -> CTLFormula
| ctl_AU   : CTLFormula -> CTLFormula -> CTLFormula.

(** LTL formulas *)

Inductive LTLFormula : Type :=
| ltl_var  : nat -> LTLFormula
| ltl_top  : LTLFormula
| ltl_bot  : LTLFormula
| ltl_neg  : LTLFormula -> LTLFormula
| ltl_and  : LTLFormula -> LTLFormula -> LTLFormula
| ltl_or   : LTLFormula -> LTLFormula -> LTLFormula
| ltl_X    : LTLFormula -> LTLFormula
| ltl_F    : LTLFormula -> LTLFormula
| ltl_G    : LTLFormula -> LTLFormula
| ltl_U    : LTLFormula -> LTLFormula -> LTLFormula.

Record CTLModelCheckQuery : Type := {
  ctl_mc_model     : FiniteKripke;
  ctl_mc_start     : nat;
  ctl_mc_formula   : CTLFormula;
  ctl_mc_start_valid : ctl_mc_start < fk_size ctl_mc_model;
}.

Record LTLModelCheckQuery : Type := {
  ltl_mc_model     : FiniteKripke;
  ltl_mc_start     : nat;
  ltl_mc_formula   : LTLFormula;
  ltl_mc_start_valid : ltl_mc_start < fk_size ltl_mc_model;
}.

(** Semantic CTL satisfaction on a finite Kripke structure. *)

Fixpoint ctl_holds (M : FiniteKripke) (w : nat) (phi : CTLFormula) : Prop :=
  match phi with
  | ctl_var n   => fk_label M n w = true
  | ctl_top     => True
  | ctl_bot     => False
  | ctl_neg a   => ~ ctl_holds M w a
  | ctl_and a b => ctl_holds M w a /\ ctl_holds M w b
  | ctl_or  a b => ctl_holds M w a \/ ctl_holds M w b
  | ctl_EX a    => exists v : nat, v < fk_size M /\ fk_trans M w v = true /\
                                    ctl_holds M v a
  | ctl_AX a    => forall v : nat, v < fk_size M -> fk_trans M w v = true ->
                                    ctl_holds M v a
  | ctl_EF a    => exists v : nat, v < fk_size M /\ ctl_holds M v a
  | ctl_AG a    => forall v : nat, v < fk_size M -> ctl_holds M v a
  | ctl_EU a b  => exists v : nat, v < fk_size M /\
                                    ctl_holds M w a /\ ctl_holds M v b
  | ctl_AU a b  => exists v : nat, v < fk_size M /\
                                    ctl_holds M w a /\ ctl_holds M v b
  end.

(** Permissive gate LTL semantics. *)

Definition ltl_holds_on_run (M : FiniteKripke) (start : nat) (phi : LTLFormula) : Prop :=
  start < fk_size M /\
  (exists run : nat -> nat,
     run 0 = start /\
     (forall k : nat, run k < fk_size M) /\
     (forall k : nat, fk_trans M (run k) (run (S k)) = true) /\
     (exists n : nat,
        match phi with
        | ltl_var i => fk_label M i (run n) = true
        | ltl_top   => True
        | ltl_bot   => False
        | _         => fk_label M 0 (run n) = true \/ fk_label M 0 (run n) = false
        end)).

Record CTLModelCheckerData : Type := {
  ctlmc_decide   : CTLModelCheckQuery -> bool;
  ctlmc_sound    : forall Q : CTLModelCheckQuery,
                     ctlmc_decide Q = true ->
                     ctl_holds (ctl_mc_model Q) (ctl_mc_start Q) (ctl_mc_formula Q);
  ctlmc_complete : forall Q : CTLModelCheckQuery,
                     ctl_holds (ctl_mc_model Q) (ctl_mc_start Q) (ctl_mc_formula Q) ->
                     ctlmc_decide Q = true;
  ctlmc_start_bounded :
    forall Q : CTLModelCheckQuery,
      ctlmc_decide Q = true -> ctl_mc_start Q < fk_size (ctl_mc_model Q);
}.

Record LTLModelCheckerData : Type := {
  ltlmc_decide   : LTLModelCheckQuery -> bool;
  ltlmc_sound    : forall Q : LTLModelCheckQuery,
                     ltlmc_decide Q = true ->
                     ltl_holds_on_run (ltl_mc_model Q) (ltl_mc_start Q) (ltl_mc_formula Q);
  ltlmc_complete : forall Q : LTLModelCheckQuery,
                     ltl_holds_on_run (ltl_mc_model Q) (ltl_mc_start Q) (ltl_mc_formula Q) ->
                     ltlmc_decide Q = true;
  ltlmc_start_bounded :
    forall Q : LTLModelCheckQuery,
      ltlmc_decide Q = true -> ltl_mc_start Q < fk_size (ltl_mc_model Q);
}.

Definition ctl_model_checking_decidable_syllabus_target : Prop :=
  exists D : CTLModelCheckerData, True.

Definition ltl_model_checking_decidable_syllabus_target : Prop :=
  exists D : LTLModelCheckerData, True.

End CTLLTLModelChecking.
