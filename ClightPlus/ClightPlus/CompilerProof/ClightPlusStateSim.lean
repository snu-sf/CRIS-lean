/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Compiler.ClightPlusgen
public import ClightPlus.CompilerProof.ClightPlusExprSim
public import ClightPlus.CompilerProof.ClightPlusAllocSim
public import ClightPlus.CompilerProof.ClightPlusFreeSim
public import ClightPlus.CompilerProof.ClightPlusGetValidPtrSim
public import ClightPlus.CompilerProof.ClightPlusUnknownCallSim
public import ClightPlus.CompilerProof.ClightPlusExtCallSim
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Simulation of compiled Clight states

Lean port of `compiler_proof/ClightPlusStateSim.v`.
-/

namespace ClightPlus

open CRIS itreeS Paco
open Iris BI Iris.Std
open Ctypes Clight Smallstep
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

section PROOF

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

@[rocq_alias Clight_wf_semantics]
theorem Clight_wf_semantics (prog : Clight.program) :
    wf_semantics (Clight.semantics2 prog) := by
  intro st
  constructor
  · intro tr st' retv FINAL STEP
    cases FINAL
    cases STEP
  · intro retv0 retv1 FINAL0 FINAL1
    cases FINAL0
    cases FINAL1
    rfl

open SimAllTAC

@[rocq_alias call_cont_is_call_cont]
theorem call_cont_is_call_cont (tcont : Clight.cont) :
    is_call_cont (call_cont tcont) := by
  induction tcont with
  | Kstop => trivial
  | Kseq s k IH => exact IH
  | Kloop1 s1 s2 k IH => exact IH
  | Kloop2 s1 s2 k IH => exact IH
  | Kswitch k IH => exact IH
  | Kcall optid f e le k IH => trivial

@[rocq_alias find_label_exists]
theorem find_label_exists
    (s : statement) (c c0 : cont) (s0 : statement)
    (l : label) (cont : cont)
    (FIND : find_label l s cont = some (s0, c)) :
    ∃ k, find_label l s c0 = some (s0, k) := by
  let P : statement → Prop := fun s =>
    ∀ c c0 s0 l cont,
      find_label l s cont = some (s0, c) →
      ∃ k, find_label l s c0 = some (s0, k)
  let P0 : labeled_statements → Prop := fun ls =>
    ∀ c c0 s0 l cont,
      find_label_ls l ls cont = some (s0, c) →
      ∃ k, find_label_ls l ls c0 = some (s0, k)
  have HS : P s := by
    apply statement.rec (motive_1 := P) (motive_2 := P0)
    case Sskip =>
      unfold P
      intro c c0 s0 l cont FIND
      simp only [find_label] at FIND
      cases FIND
    case Sassign =>
      unfold P
      intro lhs rhs c c0 s0 l cont FIND
      simp only [find_label] at FIND
      cases FIND
    case Sset =>
      unfold P
      intro id rhs c c0 s0 l cont FIND
      simp only [find_label] at FIND
      cases FIND
    case Scall =>
      unfold P
      intro dst fn args c c0 s0 l cont FIND
      simp only [find_label] at FIND
      cases FIND
    case Sbuiltin =>
      unfold P
      intro dst ef tyargs args c c0 s0 l cont FIND
      simp only [find_label] at FIND
      cases FIND
    case Ssequence =>
      intro s1 s2 IH1 IH2
      unfold P at IH1 IH2 ⊢
      intro c c0 s0 l cont FIND
      simp only [find_label] at FIND ⊢
      cases H1 : find_label l s1 (Kseq s2 cont) with
      | some sc =>
          rw [H1] at FIND
          cases FIND
          obtain ⟨k, HK⟩ :=
            IH1 c (Kseq s2 c0) s0 l (Kseq s2 cont) H1
          refine ⟨k, ?_⟩
          rw [HK]
      | none =>
          rw [H1] at FIND
          change find_label l s2 cont = some (s0, c) at FIND
          cases H10 : find_label l s1 (Kseq s2 c0) with
          | none =>
              obtain ⟨k, HK⟩ := IH2 c c0 s0 l cont FIND
              refine ⟨k, ?_⟩
              change find_label l s2 c0 = some (s0, k)
              exact HK
          | some sc =>
              rcases sc with ⟨sf, cf⟩
              obtain ⟨k, HK⟩ :=
                IH1 cf (Kseq s2 cont) sf l (Kseq s2 c0) H10
              rw [H1] at HK
              cases HK
    case Sifthenelse =>
      intro e s1 s2 IH1 IH2
      unfold P at IH1 IH2 ⊢
      intro c c0 s0 l cont FIND
      simp only [find_label] at FIND ⊢
      cases H1 : find_label l s1 cont with
      | some sc =>
          rw [H1] at FIND
          cases FIND
          obtain ⟨k, HK⟩ := IH1 c c0 s0 l cont H1
          refine ⟨k, ?_⟩
          rw [HK]
      | none =>
          rw [H1] at FIND
          change find_label l s2 cont = some (s0, c) at FIND
          cases H10 : find_label l s1 c0 with
          | none =>
              obtain ⟨k, HK⟩ := IH2 c c0 s0 l cont FIND
              refine ⟨k, ?_⟩
              change find_label l s2 c0 = some (s0, k)
              exact HK
          | some sc =>
              rcases sc with ⟨sf, cf⟩
              obtain ⟨k, HK⟩ := IH1 cf cont sf l c0 H10
              rw [H1] at HK
              cases HK
    case Sloop =>
      intro s1 s2 IH1 IH2
      unfold P at IH1 IH2 ⊢
      intro c c0 s0 l cont FIND
      simp only [find_label] at FIND ⊢
      cases H1 : find_label l s1 (Kloop1 s1 s2 cont) with
      | some sc =>
          rw [H1] at FIND
          cases FIND
          obtain ⟨k, HK⟩ :=
            IH1 c (Kloop1 s1 s2 c0) s0 l
              (Kloop1 s1 s2 cont) H1
          refine ⟨k, ?_⟩
          rw [HK]
      | none =>
          rw [H1] at FIND
          change find_label l s2 (Kloop2 s1 s2 cont) =
            some (s0, c) at FIND
          cases H10 : find_label l s1 (Kloop1 s1 s2 c0) with
          | none =>
              obtain ⟨k, HK⟩ :=
                IH2 c (Kloop2 s1 s2 c0) s0 l
                  (Kloop2 s1 s2 cont) FIND
              refine ⟨k, ?_⟩
              change find_label l s2 (Kloop2 s1 s2 c0) =
                some (s0, k)
              exact HK
          | some sc =>
              rcases sc with ⟨sf, cf⟩
              obtain ⟨k, HK⟩ :=
                IH1 cf (Kloop1 s1 s2 cont) sf l
                  (Kloop1 s1 s2 c0) H10
              rw [H1] at HK
              cases HK
    case Sbreak =>
      unfold P
      intro c c0 s0 l cont FIND
      simp only [find_label] at FIND
      cases FIND
    case Scontinue =>
      unfold P
      intro c c0 s0 l cont FIND
      simp only [find_label] at FIND
      cases FIND
    case Sreturn =>
      unfold P
      intro e c c0 s0 l cont FIND
      simp only [find_label] at FIND
      cases FIND
    case Sswitch =>
      intro e cases IH
      unfold P at ⊢
      unfold P0 at IH
      intro c c0 s0 l cont FIND
      simp only [find_label] at FIND ⊢
      exact IH c (Kswitch c0) s0 l (Kswitch cont) FIND
    case Slabel =>
      intro lbl body IH
      unfold P at IH ⊢
      intro c c0 s0 l cont FIND
      by_cases HEQ : l = lbl
      · simp only [find_label, HEQ, ite_eq_left] at FIND ⊢
        cases FIND
        exact ⟨c0, rfl⟩
      · simp only [find_label, HEQ] at FIND ⊢
        exact IH c c0 s0 l cont FIND
    case Sgoto =>
      unfold P
      intro lbl c c0 s0 l cont FIND
      simp only [find_label] at FIND
      cases FIND
    case LSnil =>
      unfold P0
      intro c c0 s0 l cont FIND
      simp only [find_label_ls] at FIND
      cases FIND
    case LScons =>
      intro key body cases IHbody IHcases
      unfold P at IHbody
      unfold P0 at IHcases ⊢
      intro c c0 s0 l cont FIND
      simp only [find_label_ls] at FIND ⊢
      cases H1 : find_label l body
          (Kseq (seq_of_labeled_statement cases) cont) with
      | some sc =>
          rw [H1] at FIND
          cases FIND
          obtain ⟨k, HK⟩ :=
            IHbody c
              (Kseq (seq_of_labeled_statement cases) c0)
              s0 l (Kseq (seq_of_labeled_statement cases) cont) H1
          refine ⟨k, ?_⟩
          rw [HK]
      | none =>
          rw [H1] at FIND
          change find_label_ls l cases cont = some (s0, c) at FIND
          cases H10 : find_label l body
              (Kseq (seq_of_labeled_statement cases) c0) with
          | none =>
              obtain ⟨k, HK⟩ := IHcases c c0 s0 l cont FIND
              refine ⟨k, ?_⟩
              change find_label_ls l cases c0 = some (s0, k)
              exact HK
          | some sc =>
              rcases sc with ⟨sf, cf⟩
              obtain ⟨k, HK⟩ :=
                IHbody cf
                  (Kseq (seq_of_labeled_statement cases) cont)
                  sf l (Kseq (seq_of_labeled_statement cases) c0) H10
              rw [H1] at HK
              cases HK
  exact HS c c0 s0 l cont FIND

@[rocq_alias split_find_label_split]
theorem split_find_label_split
    (stmt : statement) (tcont tcont_head : cont)
    (opttail : Option
      (Option ident × function × env × temp_env × cont))
    (l : label) (s : statement) (c k : cont)
    (SPLIT : split_cont tcont = (tcont_head, opttail))
    (FIND1 : find_label l stmt Kstop = some (s, c))
    (FIND2 : find_label l stmt (call_cont tcont) = some (s, k)) :
    split_cont k = (c, opttail) := by
  have HSPLITCALL :
      split_cont (call_cont tcont) =
        (call_cont tcont_head, opttail) := by
    clear FIND1 FIND2
    induction tcont generalizing tcont_head opttail with
    | Kstop =>
        simp only [split_cont] at SPLIT
        cases SPLIT
        rfl
    | Kseq stmt' tcont IH =>
        simp only [split_cont] at SPLIT
        cases HS : split_cont tcont with
        | mk head tail =>
            rw [HS] at SPLIT
            dsimp only at SPLIT
            cases SPLIT
            simpa only [call_cont] using IH head opttail HS
    | Kloop1 s1 s2 tcont IH =>
        simp only [split_cont] at SPLIT
        cases HS : split_cont tcont with
        | mk head tail =>
            rw [HS] at SPLIT
            dsimp only at SPLIT
            cases SPLIT
            simpa only [call_cont] using IH head opttail HS
    | Kloop2 s1 s2 tcont IH =>
        simp only [split_cont] at SPLIT
        cases HS : split_cont tcont with
        | mk head tail =>
            rw [HS] at SPLIT
            dsimp only at SPLIT
            cases SPLIT
            simpa only [call_cont] using IH head opttail HS
    | Kswitch tcont IH =>
        simp only [split_cont] at SPLIT
        cases HS : split_cont tcont with
        | mk head tail =>
            rw [HS] at SPLIT
            dsimp only at SPLIT
            cases SPLIT
            simpa only [call_cont] using IH head opttail HS
    | Kcall oid f e le tcont IH =>
        simp only [split_cont] at SPLIT
        cases SPLIT
        rfl
  have HHEAD : call_cont tcont_head = Kstop := by
    clear FIND1 FIND2 HSPLITCALL
    induction tcont generalizing tcont_head opttail with
    | Kstop =>
        simp only [split_cont] at SPLIT
        cases SPLIT
        rfl
    | Kseq stmt' tcont IH =>
        simp only [split_cont] at SPLIT
        cases HS : split_cont tcont with
        | mk head tail =>
            rw [HS] at SPLIT
            dsimp only at SPLIT
            cases SPLIT
            simpa only [call_cont] using IH head opttail HS
    | Kloop1 s1 s2 tcont IH =>
        simp only [split_cont] at SPLIT
        cases HS : split_cont tcont with
        | mk head tail =>
            rw [HS] at SPLIT
            dsimp only at SPLIT
            cases SPLIT
            simpa only [call_cont] using IH head opttail HS
    | Kloop2 s1 s2 tcont IH =>
        simp only [split_cont] at SPLIT
        cases HS : split_cont tcont with
        | mk head tail =>
            rw [HS] at SPLIT
            dsimp only at SPLIT
            cases SPLIT
            simpa only [call_cont] using IH head opttail HS
    | Kswitch tcont IH =>
        simp only [split_cont] at SPLIT
        cases HS : split_cont tcont with
        | mk head tail =>
            rw [HS] at SPLIT
            dsimp only at SPLIT
            cases SPLIT
            simpa only [call_cont] using IH head opttail HS
    | Kcall oid f e le tcont IH =>
        simp only [split_cont] at SPLIT
        cases SPLIT
        rfl
  rw [← HHEAD] at FIND1
  let Tail := Option
    (Option ident × function × env × temp_env × cont)
  let P : statement → Prop := fun stmt =>
    ∀ tcont tcont_head (opttail : Tail) l,
      split_cont tcont = (tcont_head, opttail) →
      ∀ c k s,
        find_label l stmt tcont_head = some (s, c) →
        find_label l stmt tcont = some (s, k) →
        split_cont k = (c, opttail)
  let P0 : labeled_statements → Prop := fun stmts =>
    ∀ tcont tcont_head (opttail : Tail) l,
      split_cont tcont = (tcont_head, opttail) →
      ∀ c k s,
        find_label_ls l stmts tcont_head = some (s, c) →
        find_label_ls l stmts tcont = some (s, k) →
        split_cont k = (c, opttail)
  have HS : P stmt := by
    apply statement.rec (motive_1 := P) (motive_2 := P0)
    case Sskip =>
      unfold P
      intro tc th tail lbl HSPLIT c' k' stmt' HFIND1 HFIND2
      simp only [find_label] at HFIND1
      cases HFIND1
    case Sassign =>
      unfold P
      intro lhs rhs tc th tail lbl HSPLIT c' k' stmt' HFIND1 HFIND2
      simp only [find_label] at HFIND1
      cases HFIND1
    case Sset =>
      unfold P
      intro id rhs tc th tail lbl HSPLIT c' k' stmt' HFIND1 HFIND2
      simp only [find_label] at HFIND1
      cases HFIND1
    case Scall =>
      unfold P
      intro dst fn args tc th tail lbl HSPLIT c' k' stmt' HFIND1 HFIND2
      simp only [find_label] at HFIND1
      cases HFIND1
    case Sbuiltin =>
      unfold P
      intro dst ef tyargs args tc th tail lbl HSPLIT c' k' stmt'
        HFIND1 HFIND2
      simp only [find_label] at HFIND1
      cases HFIND1
    case Ssequence =>
      intro s1 s2 IH1 IH2
      unfold P at IH1 IH2 ⊢
      intro tc th tail lbl HSPLIT c' k' stmt' HFIND1 HFIND2
      have HSPLITSEQ :
          split_cont (Kseq s2 tc) = (Kseq s2 th, tail) := by
        simp only [split_cont]
        rw [HSPLIT]
      simp only [find_label] at HFIND1 HFIND2
      cases HHEAD : find_label lbl s1 (Kseq s2 th) with
      | none =>
          rw [HHEAD] at HFIND1
          change find_label lbl s2 th = some (stmt', c') at HFIND1
          cases HFULL : find_label lbl s1 (Kseq s2 tc) with
          | none =>
              rw [HFULL] at HFIND2
              change find_label lbl s2 tc = some (stmt', k') at HFIND2
              exact IH2 tc th tail lbl HSPLIT c' k' stmt'
                HFIND1 HFIND2
          | some sc =>
              rcases sc with ⟨sf, kf⟩
              obtain ⟨kh, HK⟩ :=
                find_label_exists s1 kf (Kseq s2 th) sf lbl
                  (Kseq s2 tc) HFULL
              rw [HHEAD] at HK
              cases HK
      | some sc =>
          rw [HHEAD] at HFIND1
          cases HFIND1
          cases HFULL : find_label lbl s1 (Kseq s2 tc) with
          | none =>
              obtain ⟨kf, HK⟩ :=
                find_label_exists s1 c' (Kseq s2 tc) stmt' lbl
                  (Kseq s2 th) HHEAD
              rw [HFULL] at HK
              cases HK
          | some sc =>
              rw [HFULL] at HFIND2
              cases HFIND2
              exact IH1 (Kseq s2 tc) (Kseq s2 th) tail lbl
                HSPLITSEQ c' k' stmt' HHEAD HFULL
    case Sifthenelse =>
      intro e s1 s2 IH1 IH2
      unfold P at IH1 IH2 ⊢
      intro tc th tail lbl HSPLIT c' k' stmt' HFIND1 HFIND2
      simp only [find_label] at HFIND1 HFIND2
      cases HHEAD : find_label lbl s1 th with
      | none =>
          rw [HHEAD] at HFIND1
          change find_label lbl s2 th = some (stmt', c') at HFIND1
          cases HFULL : find_label lbl s1 tc with
          | none =>
              rw [HFULL] at HFIND2
              change find_label lbl s2 tc = some (stmt', k') at HFIND2
              exact IH2 tc th tail lbl HSPLIT c' k' stmt'
                HFIND1 HFIND2
          | some sc =>
              rcases sc with ⟨sf, kf⟩
              obtain ⟨kh, HK⟩ :=
                find_label_exists s1 kf th sf lbl tc HFULL
              rw [HHEAD] at HK
              cases HK
      | some sc =>
          rw [HHEAD] at HFIND1
          cases HFIND1
          cases HFULL : find_label lbl s1 tc with
          | none =>
              obtain ⟨kf, HK⟩ :=
                find_label_exists s1 c' tc stmt' lbl th HHEAD
              rw [HFULL] at HK
              cases HK
          | some sc =>
              rw [HFULL] at HFIND2
              cases HFIND2
              exact IH1 tc th tail lbl HSPLIT c' k' stmt'
                HHEAD HFULL
    case Sloop =>
      intro s1 s2 IH1 IH2
      unfold P at IH1 IH2 ⊢
      intro tc th tail lbl HSPLIT c' k' stmt' HFIND1 HFIND2
      have HSPLIT1 :
          split_cont (Kloop1 s1 s2 tc) =
            (Kloop1 s1 s2 th, tail) := by
        simp only [split_cont]
        rw [HSPLIT]
      have HSPLIT2 :
          split_cont (Kloop2 s1 s2 tc) =
            (Kloop2 s1 s2 th, tail) := by
        simp only [split_cont]
        rw [HSPLIT]
      simp only [find_label] at HFIND1 HFIND2
      cases HHEAD : find_label lbl s1 (Kloop1 s1 s2 th) with
      | none =>
          rw [HHEAD] at HFIND1
          change find_label lbl s2 (Kloop2 s1 s2 th) =
            some (stmt', c') at HFIND1
          cases HFULL : find_label lbl s1 (Kloop1 s1 s2 tc) with
          | none =>
              rw [HFULL] at HFIND2
              change find_label lbl s2 (Kloop2 s1 s2 tc) =
                some (stmt', k') at HFIND2
              exact IH2 (Kloop2 s1 s2 tc) (Kloop2 s1 s2 th)
                tail lbl HSPLIT2 c' k' stmt' HFIND1 HFIND2
          | some sc =>
              rcases sc with ⟨sf, kf⟩
              obtain ⟨kh, HK⟩ :=
                find_label_exists s1 kf (Kloop1 s1 s2 th) sf lbl
                  (Kloop1 s1 s2 tc) HFULL
              rw [HHEAD] at HK
              cases HK
      | some sc =>
          rw [HHEAD] at HFIND1
          cases HFIND1
          cases HFULL : find_label lbl s1 (Kloop1 s1 s2 tc) with
          | none =>
              obtain ⟨kf, HK⟩ :=
                find_label_exists s1 c' (Kloop1 s1 s2 tc) stmt' lbl
                  (Kloop1 s1 s2 th) HHEAD
              rw [HFULL] at HK
              cases HK
          | some sc =>
              rw [HFULL] at HFIND2
              cases HFIND2
              exact IH1 (Kloop1 s1 s2 tc) (Kloop1 s1 s2 th)
                tail lbl HSPLIT1 c' k' stmt' HHEAD HFULL
    case Sbreak =>
      unfold P
      intro tc th tail lbl HSPLIT c' k' stmt' HFIND1 HFIND2
      simp only [find_label] at HFIND1
      cases HFIND1
    case Scontinue =>
      unfold P
      intro tc th tail lbl HSPLIT c' k' stmt' HFIND1 HFIND2
      simp only [find_label] at HFIND1
      cases HFIND1
    case Sreturn =>
      unfold P
      intro e tc th tail lbl HSPLIT c' k' stmt' HFIND1 HFIND2
      simp only [find_label] at HFIND1
      cases HFIND1
    case Sswitch =>
      intro e cases IH
      unfold P at ⊢
      unfold P0 at IH
      intro tc th tail lbl HSPLIT c' k' stmt' HFIND1 HFIND2
      simp only [find_label] at HFIND1 HFIND2
      apply IH (Kswitch tc) (Kswitch th) tail lbl
      · simp only [split_cont]
        rw [HSPLIT]
      · exact HFIND1
      · exact HFIND2
    case Slabel =>
      intro lbl' body IH
      unfold P at IH ⊢
      intro tc th tail lbl HSPLIT c' k' stmt' HFIND1 HFIND2
      by_cases HEQ : lbl = lbl'
      · simp only [find_label, HEQ, ite_eq_left] at HFIND1 HFIND2
        cases HFIND1
        cases HFIND2
        exact HSPLIT
      · simp only [find_label, HEQ] at HFIND1 HFIND2
        exact IH tc th tail lbl HSPLIT c' k' stmt' HFIND1 HFIND2
    case Sgoto =>
      unfold P
      intro lbl' tc th tail lbl HSPLIT c' k' stmt' HFIND1 HFIND2
      simp only [find_label] at HFIND1
      cases HFIND1
    case LSnil =>
      unfold P0
      intro tc th tail lbl HSPLIT c' k' stmt' HFIND1 HFIND2
      simp only [find_label_ls] at HFIND1
      cases HFIND1
    case LScons =>
      intro key body cases IHbody IHcases
      unfold P at IHbody
      unfold P0 at IHcases ⊢
      intro tc th tail lbl HSPLIT c' k' stmt' HFIND1 HFIND2
      let rest := seq_of_labeled_statement cases
      have HSPLITSEQ :
          split_cont (Kseq rest tc) = (Kseq rest th, tail) := by
        simp only [split_cont]
        rw [HSPLIT]
      simp only [find_label_ls]
        at HFIND1 HFIND2
      cases HHEAD : find_label lbl body (Kseq rest th) with
      | none =>
          rw [HHEAD] at HFIND1
          change find_label_ls lbl cases th = some (stmt', c')
            at HFIND1
          cases HFULL : find_label lbl body (Kseq rest tc) with
          | none =>
              rw [HFULL] at HFIND2
              change find_label_ls lbl cases tc = some (stmt', k')
                at HFIND2
              exact IHcases tc th tail lbl HSPLIT c' k' stmt'
                HFIND1 HFIND2
          | some sc =>
              rcases sc with ⟨sf, kf⟩
              obtain ⟨kh, HK⟩ :=
                find_label_exists body kf (Kseq rest th) sf lbl
                  (Kseq rest tc) HFULL
              rw [HHEAD] at HK
              cases HK
      | some sc =>
          rw [HHEAD] at HFIND1
          cases HFIND1
          cases HFULL : find_label lbl body (Kseq rest tc) with
          | none =>
              obtain ⟨kf, HK⟩ :=
                find_label_exists body c' (Kseq rest tc) stmt' lbl
                  (Kseq rest th) HHEAD
              rw [HFULL] at HK
              cases HK
          | some sc =>
              rw [HFULL] at HFIND2
              cases HFIND2
              exact IHbody (Kseq rest tc) (Kseq rest th) tail lbl
                HSPLITSEQ c' k' stmt' HHEAD HFULL
  exact HS (call_cont tcont) (call_cont tcont_head) opttail l
    HSPLITCALL c k s FIND1 FIND2

set_option maxHeartbeats 2000000 in
@[rocq_alias match_states_sim]
theorem match_states_sim
    (prog : Clight.program) (sk : GEnv.t.{0})
    (publics : List String) (ce : cp_cenv)
    (ist : Beh.L.{0}) (cst : Clight.state)
    (ms : LMod.t.{0} (GRAUR «Σ»))
    (HASFUN : has_mem_funs (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ) ms)
    (EXTCALL_AXIOM : external_cond (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ)
      (Clight.globalenv prog).genv_genv ms
      ExtCallName.external_call.1 external_functions_sem)
    (INLINE_AXIOM : external_cond (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ)
      (Clight.globalenv prog).genv_genv ms
      ExtCallName.inline_asm.1 inline_assembly_sem)
    (MATCH : match_states (Γ := Γ) («Σ» := «Σ»)
      (α := α) (β := β) (τ := τ)
      sk (Clight.globalenv prog).genv_genv publics ce
      (Clight.globalenv prog).genv_cenv ms ist cst) :
    sim (Clight.semantics2 prog) false false ist cst := by
  unfold sim
  let R : Bool → Bool → Beh.L.{0} → Clight.state → Prop :=
    fun bsrc btgt ist cst =>
      bsrc = false ∧ btgt = false ∧
        match_states (Γ := Γ) («Σ» := «Σ»)
          (α := α) (β := β) (τ := τ)
          sk (Clight.globalenv prog).genv_genv publics ce
          (Clight.globalenv prog).genv_cenv ms ist cst
  have HCO : R <4=
      paco4 (_sim (Clight.semantics2 prog)) Bot4 := by
    apply Paco.paco4_acc
    intro rr _ CIH
    intro bsrc btgt ist cst HR
    rcases HR with ⟨rfl, rfl, MATCH⟩
    cases MATCH with
    | match_states_intro res tf pstate e te le tle tcode m tcont thl
        tcont_head opttail ktr MGE MCE ME ML WF PSTATE WFMS WFPUBLIC
        DCONT MCONT THMATCH =>
      unfold compile_funbody interp_runtime_env at THMATCH
      rw [itreeS.bind_bind] at THMATCH
      cases tcode with
      | Sskip =>
          induction tcont generalizing tcont_head pstate tf e te le tle m
              opttail ktr thl with
          | Kstop =>
              simp only [split_cont] at DCONT
              cases DCONT
              rw [itreeS.unfold_iter] at THMATCH
              simp only [handle_runtime_env] at THMATCH
              normalize
              rcases HASFUN with
                ⟨SALLOC, SFREE, LOAD, STORE, MEMCPY, SUBPTR, CMPPTR,
                  NONNULL, MALLOC, FREE, CAPTURE, GETPTR⟩
              unfold interp_runtime_free at THMATCH
              rw [itreeS.bind_bind] at THMATCH
              use_lemma (step_freeing_stack (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) (τ := τ) res)
              rename_i b_after_free m' FREE_STACK
              unfold compile_funbody at H
              normalize
              get_ret
              cases MCONT
              normalize
              normalize
              get_tau
              removeUB
              rename_i xopt x HX
              cases HX
              unfold InitI.is_int at H
              unfold compile_funbody at H
              normalize
              apply SimLEM.kill_by_ub (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) (L := Clight.semantics2 prog)
                (X := Any.t) (r := rr) (scopes := []) (thl := th)
                (ktr := fun h => False.elim h) (ktr' := fun x => Ret x)
              simpa only [itreeS.bind_ret_r, triggerUB, unwrapU, impossibleU] using H
          | Kseq s k IH =>
              cases HS : split_cont k with
              | mk head tail =>
                  simp only [split_cont] at DCONT
                  rw [HS] at DCONT
                  dsimp only at DCONT
                  cases DCONT
                  rw [itreeS.unfold_iter] at THMATCH
                  simp only [handle_runtime_env] at THMATCH
                  normalize
                  rw [SimLEM.pull_tau] at THMATCH
                  get_tau
                  apply paco4_fold
                  apply _sim._sim_intro
                  apply sim_def.sim_noevent_tgt
                  · intro tr st_tgt' STEP
                    cases STEP <;> rfl
                  · exact ⟨E0, State tf s k te tle m,
                      Clight.step_skip_seq tf s k te tle m⟩
                  · intro st_tgt' STEP
                    cases STEP
                    · apply _sim._sim_intro
                      apply sim_def.sim_progress
                      right
                      apply CIH
                      refine ⟨rfl, rfl, ?_⟩
                      apply match_states.match_states_intro res tf pstate e te
                        le tle s m k th head opttail ktr
                      · exact MGE
                      · exact MCE
                      · exact ME
                      · exact ML
                      · exact WF
                      · exact PSTATE
                      · exact WFMS
                      · exact WFPUBLIC
                      · exact HS
                      · exact MCONT
                      · unfold compile_funbody interp_runtime_env
                        rw [itreeS.bind_bind]
                        exact H
                    · rename_i CALL_CONT FREE
                      simp only [is_call_cont] at CALL_CONT
          | Kloop1 s1 s2 k IH =>
              cases HS : split_cont k with
              | mk head tail =>
                  simp only [split_cont] at DCONT
                  rw [HS] at DCONT
                  dsimp only at DCONT
                  cases DCONT
                  rw [itreeS.unfold_iter] at THMATCH
                  simp only [handle_runtime_env] at THMATCH
                  normalize
                  rw [SimLEM.pull_tau] at THMATCH
                  get_tau
                  apply paco4_fold
                  apply _sim._sim_intro
                  apply sim_def.sim_noevent_tgt
                  · intro tr st_tgt' STEP
                    cases STEP <;> rfl
                  · exact ⟨E0, State tf s2 (Kloop2 s1 s2 k) te tle m,
                      Clight.step_skip_or_continue_loop1 tf s1 s2 k te tle m
                        Sskip (Or.inl rfl)⟩
                  · intro st_tgt' STEP
                    cases STEP
                    · apply _sim._sim_intro
                      apply sim_def.sim_progress
                      right
                      apply CIH
                      refine ⟨rfl, rfl, ?_⟩
                      apply match_states.match_states_intro res tf pstate e te
                        le tle s2 m (Kloop2 s1 s2 k) th
                        (Kloop2 s1 s2 head) opttail ktr
                      · exact MGE
                      · exact MCE
                      · exact ME
                      · exact ML
                      · exact WF
                      · exact PSTATE
                      · exact WFMS
                      · exact WFPUBLIC
                      · simp only [split_cont]
                        rw [HS]
                      · exact MCONT
                      · unfold compile_funbody interp_runtime_env
                        rw [itreeS.bind_bind]
                        exact H
                    · rename_i CALL_CONT FREE
                      simp only [is_call_cont] at CALL_CONT
          | Kloop2 s1 s2 k IH =>
              cases HS : split_cont k with
              | mk head tail =>
                  simp only [split_cont] at DCONT
                  rw [HS] at DCONT
                  dsimp only at DCONT
                  cases DCONT
                  rw [itreeS.unfold_iter] at THMATCH
                  simp only [handle_runtime_env] at THMATCH
                  normalize
                  rw [SimLEM.pull_tau] at THMATCH
                  get_tau
                  apply paco4_fold
                  apply _sim._sim_intro
                  apply sim_def.sim_noevent_tgt
                  · intro tr st_tgt' STEP
                    cases STEP <;> rfl
                  · exact ⟨E0, State tf (Sloop s1 s2) k te tle m,
                      Clight.step_skip_loop2 tf s1 s2 k te tle m⟩
                  · intro st_tgt' STEP
                    cases STEP
                    · apply _sim._sim_intro
                      apply sim_def.sim_progress
                      right
                      apply CIH
                      refine ⟨rfl, rfl, ?_⟩
                      apply match_states.match_states_intro res tf pstate e te
                        le tle (Sloop s1 s2) m k th head opttail ktr
                      · exact MGE
                      · exact MCE
                      · exact ME
                      · exact ML
                      · exact WF
                      · exact PSTATE
                      · exact WFMS
                      · exact WFPUBLIC
                      · exact HS
                      · exact MCONT
                      · unfold compile_funbody interp_runtime_env
                        rw [itreeS.bind_bind]
                        exact H
                    · rename_i CALL_CONT FREE
                      simp only [is_call_cont] at CALL_CONT
          | Kswitch k IH =>
              cases HS : split_cont k with
              | mk head tail =>
                  simp only [split_cont] at DCONT
                  rw [HS] at DCONT
                  dsimp only at DCONT
                  cases DCONT
                  rw [itreeS.unfold_iter] at THMATCH
                  simp only [handle_runtime_env] at THMATCH
                  normalize
                  rw [SimLEM.pull_tau] at THMATCH
                  get_tau
                  apply paco4_fold
                  apply _sim._sim_intro
                  apply sim_def.sim_noevent_tgt
                  · intro tr st_tgt' STEP
                    cases STEP <;> rfl
                  · exact ⟨E0, State tf Sskip k te tle m,
                      Clight.step_skip_break_switch tf Sskip k te tle m
                        (Or.inl rfl)⟩
                  · intro st_tgt' STEP
                    cases STEP with
                    | step_skip_call _ _ _ _ _ _ CALL_CONT _ =>
                        simp only [is_call_cont] at CALL_CONT
                    | step_skip_break_switch =>
                        apply _sim._sim_intro
                        apply sim_def.sim_progress
                        right
                        apply CIH
                        refine ⟨rfl, rfl, ?_⟩
                        apply match_states.match_states_intro res tf pstate e te
                          le tle Sskip m k th head opttail ktr
                        · exact MGE
                        · exact MCE
                        · exact ME
                        · exact ML
                        · exact WF
                        · exact PSTATE
                        · exact WFMS
                        · exact WFPUBLIC
                        · exact HS
                        · exact MCONT
                        · unfold compile_funbody interp_runtime_env
                          rw [itreeS.bind_bind]
                          exact H
          | Kcall oid f te0 tle0 k IH =>
              simp only [split_cont] at DCONT
              cases DCONT
              rw [itreeS.unfold_iter] at THMATCH
              simp only [handle_runtime_env] at THMATCH
              normalize
              rcases HASFUN with
                ⟨SALLOC, SFREE, LOAD, STORE, MEMCPY, SUBPTR, CMPPTR,
                  NONNULL, MALLOC, FREE, CAPTURE, GETPTR⟩
              unfold interp_runtime_free at THMATCH
              rw [itreeS.bind_bind] at THMATCH
              use_lemma (step_freeing_stack (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) (τ := τ) res)
              rename_i b_after_free_call m' FREE_STACK
              unfold compile_funbody at H
              normalize
              get_ret
              cases MCONT
              rename_i tcont' opt e' le' ktr' REC ITR ME' ML' MAIN
              subst ktr
              unfold compile_funbody at H
              get_tau
              removeUB
              rename_i xopt vret HRET
              cases HRET
              normalize
              rw [SimLEM.pull_tau] at H
              get_tau
              apply paco4_fold
              apply _sim._sim_intro
              apply sim_def.sim_noevent_tgt
              · intro tr st_tgt' STEP
                cases STEP <;> rfl
              · exact ⟨E0, Returnstate Vundef
                  (Kcall oid f te0 tle0 k) m',
                  Clight.step_skip_call tf (Kcall oid f te0 tle0 k)
                    te tle m m' trivial FREE_STACK⟩
              · intro st_tgt' STEP
                cases STEP with
                | step_skip_call _ _ _ _ _ m_tgt _ FREE_TGT =>
                    have HM : m_tgt = m' :=
                      Option.some.inj (FREE_TGT.symm.trans FREE_STACK)
                    subst m_tgt
                    apply _sim._sim_intro
                    apply sim_def.sim_noevent_tgt
                    · intro tr st_tgt' STEP
                      cases STEP <;> rfl
                    · exact ⟨E0,
                        State f Sskip k te0
                          (set_opttemp oid Vundef tle0) m',
                        Clight.step_returnstate Vundef oid f te0 tle0 k m'⟩
                    · intro st_tgt' STEP
                      cases STEP
                      apply _sim._sim_intro
                      apply sim_def.sim_progress
                      left
                      apply IH (tf := f)
                        (pstate := Iris.Std.insert pstate MemI.v_mem
                          (some ((m' : mem)↑ : Any.t)))
                        (e := e') (te := te0)
                        (le := set_opttemp_alist oid Vundef le')
                        (tle := set_opttemp oid Vundef tle0)
                        (m := m') (thl := th) (tcont_head := tcont')
                        (opttail := opt) (ktr := ktr')
                      · exact ME'
                      · apply match_update_le
                        exact ML'
                      · apply Iris.Std.LawfulPartialMap.all_insert
                        · exact ⟨_, rfl⟩
                        · exact WF
                      · exact Iris.Std.lookup_insert
                      · exact MAIN
                      · exact REC
                      · unfold interp_runtime_env at H
                        rw [itreeS.bind_bind] at H
                        exact H
      | Sassign lhs rhs =>
          rw [itreeS.unfold_iter] at THMATCH
          simp only [handle_runtime_env] at THMATCH
          normalize
          use_lemma (step_eval_lvalue (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) res)
          rename_i b_lvalue lv EVAL_LVALUE
          normalize
          use_lemma (step_eval_expr (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) res)
          rename_i b_expr v2 EVAL_EXPR
          normalize
          rcases HASFUN with
            ⟨SALLOC, SFREE, LOAD, STORE, MEMCPY, SUBPTR, CMPPTR,
              NONNULL, MALLOC, FREE, CAPTURE, GETPTR⟩
          use_lemma (step_sem_cast (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) res)
          rename_i b_cast v CAST
          normalize
          use_lemma (step_assign_loc (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) res)
          rename_i m' ASSIGN
          normalize
          unfold compile_funbody at H
          rw [SimLEM.pull_tau] at H
          get_tau
          apply paco4_fold
          apply _sim._sim_intro
          apply sim_def.sim_noevent_tgt
          · intro tr st_tgt' STEP
            cases STEP <;> rfl
          · exact ⟨E0, State tf Sskip tcont te tle m',
              Clight.step_assign tf lhs rhs tcont te tle m lv v2 v m'
                EVAL_LVALUE EVAL_EXPR CAST ASSIGN⟩
          · intro st_tgt' STEP
            cases STEP
            · rename_i lv_tgt v2_tgt v_tgt m_tgt ASSIGN_TGT CAST_TGT
                EVAL_LVALUE_TGT EVAL_EXPR_TGT
              have HLV : lv_tgt = lv :=
                Clight_eval_lvalue_determ lhs (Clight.globalenv prog) te tle m
                  lv_tgt lv EVAL_LVALUE_TGT EVAL_LVALUE
              subst lv_tgt
              have HV2 : v2_tgt = v2 :=
                Clight_eval_expr_determ rhs (Clight.globalenv prog) te tle m
                  v2_tgt v2 EVAL_EXPR_TGT EVAL_EXPR
              subst v2_tgt
              have HV : v_tgt = v :=
                Option.some.inj (CAST_TGT.symm.trans CAST)
              subst v_tgt
              have HM : m_tgt = m' := by
                cases ASSIGN
                · cases ASSIGN_TGT
                  · rename_i chunk_src MODE_SRC STORE_SRC chunk_tgt
                      MODE_TGT STORE_TGT
                    have HCHUNK : chunk_tgt = chunk_src := by
                      injection MODE_TGT.symm.trans MODE_SRC
                    subst chunk_tgt
                    exact Option.some.inj (STORE_TGT.symm.trans STORE_SRC)
                  · rename_i chunk_src MODE_SRC STORE_SRC b_tgt ofs_tgt
                      bsrc_tgt ofssrc_tgt bytes_tgt TOPTR1_TGT SZ_TGT
                      MODE_TGT ALIGNED_SRC_TGT ALIGNED_DST_TGT DISJOINT_TGT
                      LOAD_TGT TOPTR2_TGT STORE_TGT
                    have HMODE : By_value chunk_src = By_copy :=
                      MODE_SRC.symm.trans MODE_TGT
                    cases HMODE
                  · rename_i chunk_src MODE_SRC STORE_SRC SZ_TGT MODE_TGT
                    have HMODE : By_value chunk_src = By_copy :=
                      MODE_SRC.symm.trans MODE_TGT
                    cases HMODE
                · cases ASSIGN_TGT
                  · rename_i b_src ofs_src bfrom_src ofsfrom_src bytes_src
                      TOPTR1_SRC SZ_SRC MODE_SRC ALIGNED_SRC_SRC
                      ALIGNED_DST_SRC DISJOINT_SRC LOAD_SRC TOPTR2_SRC
                      STORE_SRC chunk_tgt MODE_TGT STORE_TGT
                    have HMODE : By_copy = By_value chunk_tgt :=
                      MODE_SRC.symm.trans MODE_TGT
                    cases HMODE
                  · rename_i b_src ofs_src bfrom_src ofsfrom_src bytes_src
                      TOPTR1_SRC SZ_SRC MODE_SRC ALIGNED_SRC_SRC
                      ALIGNED_DST_SRC DISJOINT_SRC LOAD_SRC TOPTR2_SRC
                      STORE_SRC b_tgt ofs_tgt bfrom_tgt ofsfrom_tgt bytes_tgt
                      TOPTR1_TGT SZ_TGT MODE_TGT ALIGNED_SRC_TGT
                      ALIGNED_DST_TGT DISJOINT_TGT LOAD_TGT TOPTR2_TGT
                      STORE_TGT
                    have HPTR1 : Vptr b_tgt ofs_tgt = Vptr b_src ofs_src :=
                      Option.some.inj (TOPTR1_TGT.symm.trans TOPTR1_SRC)
                    injection HPTR1 with HB1 HOFS1
                    subst b_tgt
                    subst ofs_tgt
                    have HPTR2 :
                        Vptr bfrom_tgt ofsfrom_tgt =
                          Vptr bfrom_src ofsfrom_src :=
                      Option.some.inj (TOPTR2_TGT.symm.trans TOPTR2_SRC)
                    injection HPTR2 with HB2 HOFS2
                    subst bfrom_tgt
                    subst ofsfrom_tgt
                    have HBYTES : bytes_tgt = bytes_src :=
                      Option.some.inj (LOAD_TGT.symm.trans LOAD_SRC)
                    subst bytes_tgt
                    exact Option.some.inj (STORE_TGT.symm.trans STORE_SRC)
                  · rename_i b_src ofs_src bfrom_src ofsfrom_src bytes_src
                      TOPTR1_SRC SZ_SRC MODE_SRC ALIGNED_SRC_SRC
                      ALIGNED_DST_SRC DISJOINT_SRC LOAD_SRC TOPTR2_SRC
                      STORE_SRC SZ_TGT MODE_TGT
                    change Ctypes.sizeof (Clight.globalenv prog).genv_cenv
                      (typeof lhs) = 0 at SZ_TGT
                    rw [SZ_TGT] at SZ_SRC
                    omega
                · cases ASSIGN_TGT
                  · rename_i SZ_SRC MODE_SRC chunk_tgt MODE_TGT STORE_TGT
                    have HMODE : By_copy = By_value chunk_tgt :=
                      MODE_SRC.symm.trans MODE_TGT
                    cases HMODE
                  · rename_i SZ_SRC MODE_SRC b_tgt ofs_tgt bfrom_tgt
                      ofsfrom_tgt bytes_tgt TOPTR1_TGT SZ_TGT MODE_TGT
                      ALIGNED_SRC_TGT ALIGNED_DST_TGT DISJOINT_TGT LOAD_TGT
                      TOPTR2_TGT STORE_TGT
                    change Ctypes.sizeof (Clight.globalenv prog).genv_cenv
                      (typeof lhs) > 0 at SZ_TGT
                    rw [SZ_SRC] at SZ_TGT
                    omega
                  · rfl
              subst m_tgt
              apply _sim._sim_intro
              apply sim_def.sim_progress
              right
              apply CIH
              refine ⟨rfl, rfl, ?_⟩
              apply match_states.match_states_intro res tf
                (PartialMap.insert pstate MemI.v_mem
                  (some (((m' : mem)↑) : Any.t.{0})))
                e te le tle Sskip m' tcont th tcont_head opttail ktr
              · exact MGE
              · exact MCE
              · exact ME
              · exact ML
              · apply Iris.Std.LawfulPartialMap.all_insert
                · exact ⟨_, rfl⟩
                · exact WF
              · exact Iris.Std.lookup_insert
              · exact WFMS
              · exact WFPUBLIC
              · exact DCONT
              · exact MCONT
              · unfold compile_funbody interp_runtime_env
                rw [itreeS.bind_bind]
                exact H
            · rename_i SKIP_OR_CONTINUE
              rcases SKIP_OR_CONTINUE with HCONTRA | HCONTRA <;>
                cases HCONTRA
            · rename_i SKIP_OR_BREAK
              rcases SKIP_OR_BREAK with HCONTRA | HCONTRA <;>
                cases HCONTRA
      | Sset id rhs =>
          rw [itreeS.unfold_iter] at THMATCH
          simp only [handle_runtime_env] at THMATCH
          normalize
          use_lemma (step_eval_expr (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) res)
          rename_i b_eval v EVAL
          normalize
          unfold compile_funbody at H
          rw [SimLEM.pull_tau] at H
          get_tau
          apply paco4_fold
          apply _sim._sim_intro
          apply sim_def.sim_noevent_tgt
          · intro tr st_tgt' STEP
            cases STEP <;> rfl
          · exact ⟨E0,
              State tf Sskip tcont te (PTree.set id v tle) m,
              Clight.step_set tf id rhs tcont te tle m v EVAL⟩
          · intro st_tgt' STEP
            cases STEP
            · rename_i v_tgt EVAL_TGT
              have HV : v_tgt = v :=
                Clight_eval_expr_determ rhs (Clight.globalenv prog) te tle m
                  v_tgt v EVAL_TGT EVAL
              subst v_tgt
              apply _sim._sim_intro
              apply sim_def.sim_progress
              right
              apply CIH
              refine ⟨rfl, rfl, ?_⟩
              apply match_states.match_states_intro res tf pstate e te
                (alist_add id v le) (PTree.set id v tle) Sskip m tcont th
                tcont_head opttail ktr
              · exact MGE
              · exact MCE
              · exact ME
              · exact match_update_le le tle (some id) v ML
              · exact WF
              · exact PSTATE
              · exact WFMS
              · exact WFPUBLIC
              · exact DCONT
              · exact MCONT
              · unfold compile_funbody interp_runtime_env
                rw [itreeS.bind_bind]
                exact H
            · rename_i SKIP_OR_CONTINUE
              rcases SKIP_OR_CONTINUE with HCONTRA | HCONTRA <;>
                cases HCONTRA
            · rename_i SKIP_OR_BREAK
              rcases SKIP_OR_BREAK with HCONTRA | HCONTRA <;>
                cases HCONTRA
      | Scall optid fn args =>
          rw [itreeS.unfold_iter] at THMATCH
          simp only [handle_runtime_env] at THMATCH
          normalize
          unfold scall_c scall_c_body scall_c_body_main at THMATCH
          cases hfun : Cop.classify_fun (typeof fn) with
          | fun_default =>
              rw [hfun] at THMATCH
              removeUB
          | fun_case_f tyargs tyres cconv =>
              rw [hfun] at THMATCH
              dsimp only at THMATCH
              normalize
              use_lemma (step_eval_expr (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) res)
              rename_i b_eval_call vf EVAL
              normalize
              use_lemma (step_eval_exprlist (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) res)
              rename_i b_args_call vargs EVAL_ARGS
              normalize
              have himpossible_bind {A : Type}
                  (k : A → itree (crisE «Σ») Any.t) :
                  ITree.bind
                      (ITree.bind
                        (trigger (E := coreE) (F := crisE «Σ»)
                          (EventProp False) (coreE.Take (EventProp False)))
                        (fun h : EventProp False =>
                          (False.elim h.down.down : itree (crisE «Σ») A)))
                      k =
                    (CRIS.impossibleU (E := crisE «Σ») :
                      itree (crisE «Σ») Any.t) := by
                exact CRIS.impossibleU_bind k
              have take_false_bind {A : Type 1}
                  (k : EventProp False → itree (crisE «Σ») A) :
                  (h <- trigger (E := coreE) (F := crisE «Σ»)
                      (EventProp False) (coreE.Take (EventProp False)) ;;
                    k h) =
                    CRIS.impossibleU (E := crisE «Σ») (A := A) := by
                unfold CRIS.impossibleU
                apply congrArg
                funext h
                exact False.elim h.down.down
              cases vf with
              | Vundef =>
                  dsimp only at H
                  removeUB
              | Vint i =>
                  dsimp only at H
                  removeUB
              | Vlong i =>
                  dsimp only at H
                  removeUB
              | Vfloat f =>
                  dsimp only at H
                  removeUB
              | Vsingle f =>
                  dsimp only at H
                  removeUB
              | Vptr b ofs =>
                  dsimp only at H
                  cases hofs : Ptrofs.eq ofs Ptrofs.zero with
                  | false =>
                      rw [hofs] at H
                      removeUB
                  | true =>
                      rw [hofs] at H
                      simp only at H
                      rw [ite_eq_left True.intro] at H
                      cases hsk : sk[(Nat.pred (Pos.toNat b))]? with
                      | none =>
                          rw [hsk] at H
                          removeUB
                      | some pair =>
                          rw [hsk] at H
                          rcases pair with ⟨gsym, gdAny⟩
                          normalize
                          normalize
                          removeUB
                          rename_i _ pair' heq_pair
                          have hpair : (gsym, gdAny) = pair' :=
                            Option.some.inj heq_pair
                          subst pair'
                          cases hdown : Any.downcast
                              (T := globdef Clight.fundef Ctypes.type) gdAny with
                          | none =>
                              rw [hdown] at H
                              dsimp only at H
                              unfold compile_funbody at H
                              rw [himpossible_bind] at H
                              apply SimLEM.kill_by_ub (Γ := Γ) («Σ» := «Σ»)
                                (α := α) (β := β) (τ := τ)
                                (L := Clight.semantics2 prog) (X := Any.t)
                                (r := rr) (scopes := []) (thl := th)
                                (ktr := fun h => False.elim h)
                                (ktr' := ktr)
                              exact H
                          | some gd =>
                              rw [hdown] at H
                              normalize
                              cases gd with
                              | Gvar gv =>
                                  dsimp only at H
                                  unfold compile_funbody at H
                                  rw [himpossible_bind] at H
                                  apply SimLEM.kill_by_ub (Γ := Γ)
                                    («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                                    (L := Clight.semantics2 prog)
                                    (X := Any.t) (r := rr) (scopes := [])
                                    (thl := th)
                                    (ktr := fun h => False.elim h)
                                    (ktr' := ktr)
                                  exact H
                              | Gfun fd =>
                                  dsimp only at H
                                  normalize
                                  by_cases htype :
                                      type_of_fundef fd =
                                        Tfunction tyargs tyres cconv
                                  · rw [ite_eq_left htype] at H
                                    have HUP :
                                        (((Gfun fd :
                                          globdef Clight.fundef Ctypes.type)↑) :
                                            Any.t) = gdAny :=
                                      Any.downcast_upcast (Gfun fd) gdAny hdown
                                    have hsk_up :
                                        sk[Nat.pred (Pos.toNat b)]? =
                                          some (gsym,
                                            (((Gfun fd :
                                              globdef Clight.fundef
                                                Ctypes.type)↑) : Any.t)) := by
                                      rw [HUP]
                                      exact hsk
                                    rcases MGE with
                                      ⟨WFSK, MSYM, ELEM, MSYMREV⟩
                                    have hfind :=
                                      ELEM gsym (Nat.pred (Pos.toNat b))
                                        (Gfun fd) hsk_up
                                    have HBLK :
                                        Pos.of_succ_nat
                                            (Nat.pred (Pos.toNat b)) = b := by
                                      apply Pos.Pos_toNat_inj
                                      unfold Pos.of_succ_nat
                                      have HTO' : ∀ n : Nat,
                                          (Pos.ofNat n).toNat = n + 1 := by
                                        intro n
                                        induction n with
                                        | zero => rfl
                                        | succ n IH =>
                                            simp only [Pos.ofNat,
                                              Pos.succ_toNat, IH]
                                      rw [HTO']
                                      exact Nat.succ_pred_eq_of_pos
                                        (Pos.Pos_toNat_pos b)
                                    rw [HBLK] at hfind
                                    have HOFS : ofs = Ptrofs.zero :=
                                      Ptrofs.same_if_eq ofs Ptrofs.zero hofs
                                    have HFIND :
                                        Genv.find_funct
                                            (Clight.globalenv prog).genv_genv
                                            (Vptr b ofs) = some fd := by
                                      unfold Genv.find_funct
                                        Genv.find_funct_ptr
                                      rw [HOFS]
                                      dsimp only
                                      rw [hfind]
                                      rw [ite_eq_left rfl]
                                    apply paco4_fold
                                    apply _sim._sim_intro
                                    apply sim_def.sim_noevent_tgt
                                    · intro tr st_tgt' STEP
                                      cases STEP <;> rfl
                                    · exact ⟨E0,
                                        Callstate fd vargs
                                          (Kcall optid tf te tle tcont) m,
                                        Clight.step_call tf optid fn args
                                          tcont te tle m tyargs tyres cconv
                                          (Vptr b ofs) vargs fd hfun EVAL
                                          EVAL_ARGS HFIND htype⟩
                                    · intro st_tgt' STEP
                                      cases STEP
                                      · rename_i tyargs_tgt tyres_tgt cconv_tgt
                                          vf_tgt vargs_tgt fd_tgt FIND_TGT
                                          TYPE_TGT CLASSIFY_TGT EVAL_TGT
                                          EVAL_ARGS_TGT
                                        have HCLASS :
                                            Cop.fun_case_f tyargs tyres cconv =
                                              Cop.fun_case_f tyargs_tgt
                                                tyres_tgt cconv_tgt :=
                                          hfun.symm.trans CLASSIFY_TGT
                                        cases HCLASS
                                        have HVF : vf_tgt = Vptr b ofs :=
                                          Clight_eval_expr_determ fn
                                            (Clight.globalenv prog) te tle m
                                            vf_tgt (Vptr b ofs) EVAL_TGT EVAL
                                        subst vf_tgt
                                        have HFD : fd_tgt = fd :=
                                          Option.some.inj
                                            (FIND_TGT.symm.trans HFIND)
                                        subst fd_tgt
                                        have HVARGS : vargs_tgt = vargs :=
                                          Clight_eval_exprlist_determ args
                                            vargs_tgt vargs
                                            (Clight.globalenv prog) te tle m
                                            tyargs EVAL_ARGS_TGT EVAL_ARGS
                                        subst vargs_tgt
                                        cases fd with
                                        | Internal f =>
                                            apply paco4_unfold
                                              (_sim
                                                (Clight.semantics2 prog))
                                              (sim_mon
                                                (Clight.semantics2 prog)) rr
                                            unfold CRIS.ccallU at H
                                            normalize
                                            have FFIND := WFMS gsym f
                                              (List.mem_of_getElem? hsk_up)
                                            get_call
                                            unfold ModTr.trans_fnsem
                                              SB.sandbox_body at H
                                            unfold interp_function CRIS.cfunU
                                              at H
                                            normalize
                                            normalize
                                            dsimp only [SModTr.trans_fnsem,
                                              SModTr.HoareFun] at H
                                            rw [Any.upcast_downcast] at H
                                            normalize
                                            unfold CRIS.unwrapU at H
                                            simp only [itreeS.bind_ret_l] at H
                                            rw [SBRed.tau, Red.tau,
                                              itreeS.bind_tau] at H
                                            get_tau
                                            normalize
                                            rcases HASFUN with
                                              ⟨SALLOC, SFREE, LOAD, STORE,
                                                MEMCPY, SUBPTR, CMPPTR,
                                                NONNULL, MALLOC, FREE,
                                                CAPTURE, GETPTR⟩
                                            apply step_function_entry2
                                              (Γ := Γ) («Σ» := «Σ»)
                                              (α := α) (β := β) (τ := τ)
                                              (L := Clight.semantics2 prog)
                                              (b' := true) (b := true)
                                              (r := rr)
                                              (tstate := Callstate
                                                (Ctypes.fundef.Internal f)
                                                vargs
                                                (Kcall optid tf te tle tcont)
                                                m)
                                              (ms := ms)
                                              (prog_ge := Clight.globalenv prog)
                                              (ce := ce)
                                              (tce :=
                                                (Clight.globalenv prog).genv_cenv)
                                              (m := m) (pstate := pstate)
                                              (thl := th) (WF := WF)
                                              (PSTATE := PSTATE)
                                              (FFIND := SALLOC) (EQ1 := rfl)
                                              (MCE := MCE) (f := f)
                                              (vl := vargs) (THMATCH := H)
                                            intro b_entry e_entry le_entry
                                              te_entry tle_entry m_entry th
                                              HB ENTRY ME_ENTRY ML_ENTRY H
                                            normalize
                                            apply paco4_fold
                                            apply _sim._sim_intro
                                            apply sim_def.sim_noevent_tgt
                                            · intro tr st_tgt' STEP
                                              cases STEP
                                              rfl
                                            · exact ⟨E0,
                                                State f f.fn_body
                                                  (Kcall optid tf te tle tcont)
                                                  te_entry tle_entry m_entry,
                                                Clight.step_internal_function
                                                  f vargs
                                                  (Kcall optid tf te tle tcont)
                                                  m te_entry tle_entry m_entry
                                                  ENTRY⟩
                                            · intro st_tgt' STEP
                                              cases STEP
                                              rename_i HBOT pairOpt th_before
                                                H_before e_tgt le_tgt m_tgt
                                                ENTRY_TGT
                                              cases ENTRY with
                                              | function_entry2_intro
                                                  _ _ _ ALLOC BIND =>
                                                cases ENTRY_TGT with
                                                | function_entry2_intro
                                                    _ _ _ ALLOC_TGT
                                                    BIND_TGT =>
                                                  have HENTRY :=
                                                    alloc_variables_determ
                                                      f.fn_vars te_entry
                                                      e_tgt
                                                      (Clight.globalenv prog)
                                                      Clight.empty_env m
                                                      m_entry m_tgt ALLOC
                                                      ALLOC_TGT
                                                  rcases HENTRY with
                                                    ⟨HENV, HMEM⟩
                                                  subst e_tgt
                                                  subst m_tgt
                                                  have HTEMP :
                                                      tle_entry = le_tgt :=
                                                    Option.some.inj
                                                      (BIND.symm.trans
                                                        BIND_TGT)
                                                  subst le_tgt
                                                  have HBOOL :
                                                      b_entry = true :=
                                                    HB rfl
                                                  subst b_entry
                                                  apply _sim._sim_intro
                                                  apply sim_def.sim_progress
                                                  right
                                                  apply CIH
                                                  refine ⟨rfl, rfl, ?_⟩
                                                  let ktr_new :
                                                      Any.t.{0} →
                                                        Citree.{0}
                                                          (lmodE.{0}
                                                            (GRAUR «Σ»))
                                                          Any.t.{0} :=
                                                    fun anycalleev =>
                                                      Tau
                                                        (anyv <-
                                                          compile_funbody
                                                            (Γ := Γ)
                                                            («Σ» := «Σ»)
                                                            (α := α) (β := β)
                                                            (τ := τ)
                                                            (calleev <-
                                                              CRIS.unwrapU
                                                                (E :=
                                                                  crisE.{0}
                                                                    «Σ»)
                                                                (Any.downcast
                                                                  (T := val)
                                                                  anycalleev) ;;
                                                             callerv <- Tau
                                                               (interp_runtime_env
                                                                 sk ce publics tf
                                                                 (Sskip,
                                                                   tcont_head,
                                                                   e,
                                                                   set_opttemp_alist
                                                                     optid
                                                                     calleev le)) ;;
                                                             Ret
                                                               (((callerv : val)↑) :
                                                                 Any.t.{0})) ;;
                                                         ktr anyv)
                                                  apply
                                                    match_states.match_states_intro
                                                      res f
                                                      (PartialMap.insert pstate
                                                        MemI.v_mem
                                                        (some
                                                          (((m_entry : mem)↑) :
                                                            Any.t.{0})))
                                                      e_entry te_entry le_entry
                                                      tle_entry f.fn_body
                                                      m_entry
                                                      (Kcall optid tf te tle
                                                        tcont)
                                                      th Kstop
                                                      (some
                                                        (optid, tf, te, tle,
                                                          tcont))
                                                      ktr_new
                                                  · exact
                                                      match_genv.match_genv_intro
                                                        WFSK MSYM ELEM MSYMREV
                                                  · exact MCE
                                                  · exact ME_ENTRY
                                                  · exact ML_ENTRY
                                                  · apply
                                                      Iris.Std.LawfulPartialMap.all_insert
                                                    · exact ⟨_, rfl⟩
                                                    · exact WF
                                                  · exact Iris.Std.lookup_insert
                                                  · exact WFMS
                                                  · exact WFPUBLIC
                                                  · rfl
                                                  · apply
                                                      match_cont.case_load_cont
                                                        optid tf tcont
                                                        tcont_head opttail e te
                                                        le tle ktr_new ktr
                                                    · exact DCONT
                                                    · exact ME
                                                    · exact ML
                                                    · rfl
                                                    · exact MCONT
                                                  · unfold ktr_new
                                                    unfold compile_funbody
                                                      interp_runtime_env at H ⊢
                                                    dsimp only at H ⊢
                                                    rw [itreeS.bind_bind] at H ⊢
                                                    rw [H]
                                                    congr 1
                                                    apply congrArg
                                                    funext anyv
                                                    congr 1
                                                    apply congrArg
                                                      (fun z => ITree.bind z ktr)
                                                    congr 1
                                                    congr 1
                                                    congr 1
                                                    unfold CRIS.unwrapU
                                                    congr 1
                                                    funext calleev
                                                    rw [itreeS.bind_tau]
                                                    rw [itreeS.bind_tau]
                                                    rw [itreeS.bind_bind]
                                        | External ef targs tres cc =>
                                            apply paco4_unfold
                                              (_sim (Clight.semantics2 prog))
                                              (sim_mon
                                                (Clight.semantics2 prog))
                                              rr
                                            cases ef with
                                            | EF_external fn sig =>
                                                apply step_extcall
                                                  (Γ := Γ) («Σ» := «Σ»)
                                                  (α := α) (β := β) (τ := τ)
                                                  (prog := prog) (r := rr)
                                                  (ms := ms) (m := m)
                                                  (pstate := pstate)
                                                  (thl := th) (k := tcont)
                                                  (WF := WF) (PSTATE := PSTATE)
                                                  (tf := tf) (te := te)
                                                  (tle := tle) (oid := optid)
                                                  (fn := fn) (sig := sig)
                                                  (vl := vargs)
                                                · exact ⟨targs, Or.inl
                                                    ⟨tres, cc, Or.inl rfl⟩⟩
                                                · exact EXTCALL_AXIOM
                                                · exact H
                                                · intro m' retv th' THMATCH'
                                                  normalize
                                                  unfold compile_funbody
                                                    at THMATCH'
                                                  rw [SimLEM.pull_tau]
                                                    at THMATCH'
                                                  get_tau
                                                  apply paco4_fold
                                                  apply _sim._sim_intro
                                                  apply sim_def.sim_progress
                                                  right
                                                  apply CIH
                                                  refine ⟨rfl, rfl, ?_⟩
                                                  apply
                                                    match_states.match_states_intro
                                                      res tf
                                                      (Iris.Std.insert pstate
                                                        MemI.v_mem
                                                        (some
                                                          ((m' : mem)↑ :
                                                            Any.t)))
                                                      e te
                                                      (set_opttemp_alist optid
                                                        retv le)
                                                      (set_opttemp optid retv
                                                        tle)
                                                      Sskip m' tcont th
                                                      tcont_head opttail ktr
                                                  · exact
                                                      match_genv.match_genv_intro
                                                        WFSK MSYM ELEM MSYMREV
                                                  · exact MCE
                                                  · exact ME
                                                  · apply match_update_le
                                                    exact ML
                                                  · apply
                                                      Iris.Std.LawfulPartialMap.all_insert
                                                    · exact ⟨_, rfl⟩
                                                    · exact WF
                                                  · exact Iris.Std.lookup_insert
                                                  · exact WFMS
                                                  · exact WFPUBLIC
                                                  · exact DCONT
                                                  · exact MCONT
                                                  · unfold compile_funbody
                                                      interp_runtime_env
                                                    rw [itreeS.bind_bind]
                                                    exact H
                                            | EF_builtin fn sig =>
                                                cases hlookup :
                                                    lookup_builtin_function
                                                      fn sig with
                                                | none =>
                                                    apply step_extcall
                                                      (Γ := Γ) («Σ» := «Σ»)
                                                      (α := α) (β := β)
                                                      (τ := τ) (prog := prog)
                                                      (r := rr) (ms := ms)
                                                      (m := m)
                                                      (pstate := pstate)
                                                      (thl := th) (k := tcont)
                                                      (WF := WF)
                                                      (PSTATE := PSTATE)
                                                      (tf := tf) (te := te)
                                                      (tle := tle)
                                                      (oid := optid) (fn := fn)
                                                      (sig := sig) (vl := vargs)
                                                    · exact ⟨targs, Or.inl
                                                        ⟨tres, cc, Or.inr
                                                          (Or.inl
                                                            ⟨rfl, hlookup⟩)⟩⟩
                                                    · exact EXTCALL_AXIOM
                                                    · simpa only [_extcall_c,
                                                        hlookup] using H
                                                    · intro m' retv th' THMATCH'
                                                      normalize
                                                      unfold compile_funbody
                                                        at THMATCH'
                                                      rw [SimLEM.pull_tau]
                                                        at THMATCH'
                                                      get_tau
                                                      apply paco4_fold
                                                      apply _sim._sim_intro
                                                      apply
                                                        sim_def.sim_progress
                                                      right
                                                      apply CIH
                                                      refine ⟨rfl, rfl, ?_⟩
                                                      apply
                                                        match_states.match_states_intro
                                                          res tf
                                                          (Iris.Std.insert pstate
                                                            MemI.v_mem
                                                            (some
                                                              ((m' : mem)↑ :
                                                                Any.t)))
                                                          e te
                                                          (set_opttemp_alist
                                                            optid retv le)
                                                          (set_opttemp optid
                                                            retv tle)
                                                          Sskip m' tcont th
                                                          tcont_head opttail ktr
                                                      · exact
                                                          match_genv.match_genv_intro
                                                            WFSK MSYM ELEM
                                                            MSYMREV
                                                      · exact MCE
                                                      · exact ME
                                                      · apply match_update_le
                                                        exact ML
                                                      · apply
                                                          Iris.Std.LawfulPartialMap.all_insert
                                                        · exact ⟨_, rfl⟩
                                                        · exact WF
                                                      · exact
                                                          Iris.Std.lookup_insert
                                                      · exact WFMS
                                                      · exact WFPUBLIC
                                                      · exact DCONT
                                                      · exact MCONT
                                                      · unfold compile_funbody
                                                          interp_runtime_env
                                                        rw [itreeS.bind_bind]
                                                        exact H
                                                | some bf =>
                                                    simp only [_extcall_c,
                                                      hlookup] at H
                                                    cases hsem :
                                                        builtin_function_sem
                                                          bf vargs with
                                                    | none =>
                                                        rw [hsem] at H
                                                        unfold CRIS.unwrapU at H
                                                        dsimp only at H
                                                        unfold compile_funbody
                                                          at H
                                                        rw [CRIS.impossibleU_bind]
                                                          at H
                                                        apply SimLEM.kill_by_ub
                                                          (Γ := Γ) («Σ» := «Σ»)
                                                          (α := α) (β := β)
                                                          (τ := τ)
                                                          (L :=
                                                            Clight.semantics2 prog)
                                                          (X := Any.t) (r := rr)
                                                          (scopes := [])
                                                          (thl := th)
                                                          (ktr := fun h =>
                                                            False.elim h)
                                                          (ktr' := ktr)
                                                        exact H
                                                    | some retv =>
                                                        rw [hsem] at H
                                                        unfold CRIS.unwrapU at H
                                                        rw [itreeS.bind_ret_l]
                                                          at H
                                                        normalize
                                                        unfold compile_funbody
                                                          at H
                                                        rw [SimLEM.pull_tau] at H
                                                        get_tau
                                                        apply paco4_fold
                                                        apply _sim._sim_intro
                                                        apply
                                                          sim_def.sim_noevent_tgt
                                                        · intro tr st_tgt' STEP
                                                          cases STEP
                                                          rename_i vres tr' m''
                                                            EXTCALL
                                                          simp only [external_call,
                                                            builtin_or_external_sem,
                                                            hlookup] at EXTCALL
                                                          cases EXTCALL
                                                          rfl
                                                        · refine ⟨E0,
                                                            Returnstate retv
                                                              (Kcall optid tf te
                                                                tle tcont) m,
                                                            ?_⟩
                                                          apply
                                                            Clight.step_external_function
                                                          simp only [external_call,
                                                            builtin_or_external_sem,
                                                            hlookup]
                                                          exact
                                                            known_builtin_sem_intro
                                                              vargs retv m hsem
                                                        · intro st_tgt' STEP
                                                          cases STEP
                                                          rename_i vres tr' m''
                                                            EXTCALL
                                                          simp only [external_call,
                                                            builtin_or_external_sem,
                                                            hlookup] at EXTCALL
                                                          cases EXTCALL
                                                          rename_i HSEM_TGT
                                                          have HRETV :
                                                              tr' = retv :=
                                                            Option.some.inj
                                                              (HSEM_TGT.symm.trans
                                                                hsem)
                                                          subst tr'
                                                          apply _sim._sim_intro
                                                          apply
                                                            sim_def.sim_noevent_tgt
                                                          · intro tr st_tgt' STEP
                                                            cases STEP <;> rfl
                                                          · exact ⟨E0,
                                                              State tf Sskip tcont
                                                                te
                                                                (set_opttemp optid
                                                                  retv tle) m,
                                                              Clight.step_returnstate
                                                                retv optid tf te tle
                                                                tcont m⟩
                                                          · intro st_tgt' STEP
                                                            cases STEP
                                                            apply _sim._sim_intro
                                                            apply
                                                              sim_def.sim_progress
                                                            right
                                                            apply CIH
                                                            refine ⟨rfl, rfl, ?_⟩
                                                            apply
                                                              match_states.match_states_intro
                                                                res tf pstate e te
                                                                (set_opttemp_alist
                                                                  optid retv le)
                                                                (set_opttemp optid
                                                                  retv tle)
                                                                Sskip m tcont th
                                                                tcont_head opttail ktr
                                                            · exact
                                                                match_genv.match_genv_intro
                                                                  WFSK MSYM ELEM
                                                                  MSYMREV
                                                            · exact MCE
                                                            · exact ME
                                                            · apply match_update_le
                                                              exact ML
                                                            · exact WF
                                                            · exact PSTATE
                                                            · exact WFMS
                                                            · exact WFPUBLIC
                                                            · exact DCONT
                                                            · exact MCONT
                                                            · unfold compile_funbody
                                                                interp_runtime_env
                                                              rw [itreeS.bind_bind]
                                                              exact H
                                            | EF_runtime fn sig =>
                                                cases hlookup :
                                                    lookup_builtin_function
                                                      fn sig with
                                                | none =>
                                                    apply step_extcall
                                                      (Γ := Γ) («Σ» := «Σ»)
                                                      (α := α) (β := β)
                                                      (τ := τ) (prog := prog)
                                                      (r := rr) (ms := ms)
                                                      (m := m)
                                                      (pstate := pstate)
                                                      (thl := th) (k := tcont)
                                                      (WF := WF)
                                                      (PSTATE := PSTATE)
                                                      (tf := tf) (te := te)
                                                      (tle := tle)
                                                      (oid := optid) (fn := fn)
                                                      (sig := sig) (vl := vargs)
                                                    · exact ⟨targs, Or.inl
                                                        ⟨tres, cc, Or.inr
                                                          (Or.inr
                                                            ⟨rfl, hlookup⟩)⟩⟩
                                                    · exact EXTCALL_AXIOM
                                                    · simpa only [_extcall_c,
                                                        hlookup] using H
                                                    · intro m' retv th' THMATCH'
                                                      normalize
                                                      unfold compile_funbody
                                                        at THMATCH'
                                                      rw [SimLEM.pull_tau]
                                                        at THMATCH'
                                                      get_tau
                                                      apply paco4_fold
                                                      apply _sim._sim_intro
                                                      apply
                                                        sim_def.sim_progress
                                                      right
                                                      apply CIH
                                                      refine ⟨rfl, rfl, ?_⟩
                                                      apply
                                                        match_states.match_states_intro
                                                          res tf
                                                          (Iris.Std.insert pstate
                                                            MemI.v_mem
                                                            (some
                                                              ((m' : mem)↑ :
                                                                Any.t)))
                                                          e te
                                                          (set_opttemp_alist
                                                            optid retv le)
                                                          (set_opttemp optid
                                                            retv tle)
                                                          Sskip m' tcont th
                                                          tcont_head opttail ktr
                                                      · exact
                                                          match_genv.match_genv_intro
                                                            WFSK MSYM ELEM
                                                            MSYMREV
                                                      · exact MCE
                                                      · exact ME
                                                      · apply match_update_le
                                                        exact ML
                                                      · apply
                                                          Iris.Std.LawfulPartialMap.all_insert
                                                        · exact ⟨_, rfl⟩
                                                        · exact WF
                                                      · exact
                                                          Iris.Std.lookup_insert
                                                      · exact WFMS
                                                      · exact WFPUBLIC
                                                      · exact DCONT
                                                      · exact MCONT
                                                      · unfold compile_funbody
                                                          interp_runtime_env
                                                        rw [itreeS.bind_bind]
                                                        exact H
                                                | some bf =>
                                                    simp only [_extcall_c,
                                                      hlookup] at H
                                                    cases hsem :
                                                        builtin_function_sem
                                                          bf vargs with
                                                    | none =>
                                                        rw [hsem] at H
                                                        unfold CRIS.unwrapU at H
                                                        dsimp only at H
                                                        unfold compile_funbody
                                                          at H
                                                        rw [CRIS.impossibleU_bind]
                                                          at H
                                                        apply SimLEM.kill_by_ub
                                                          (Γ := Γ) («Σ» := «Σ»)
                                                          (α := α) (β := β)
                                                          (τ := τ)
                                                          (L :=
                                                            Clight.semantics2 prog)
                                                          (X := Any.t) (r := rr)
                                                          (scopes := [])
                                                          (thl := th)
                                                          (ktr := fun h =>
                                                            False.elim h)
                                                          (ktr' := ktr)
                                                        exact H
                                                    | some retv =>
                                                        rw [hsem] at H
                                                        unfold CRIS.unwrapU at H
                                                        rw [itreeS.bind_ret_l]
                                                          at H
                                                        normalize
                                                        unfold compile_funbody
                                                          at H
                                                        rw [SimLEM.pull_tau] at H
                                                        get_tau
                                                        apply paco4_fold
                                                        apply _sim._sim_intro
                                                        apply
                                                          sim_def.sim_noevent_tgt
                                                        · intro tr st_tgt' STEP
                                                          cases STEP
                                                          rename_i vres tr' m''
                                                            EXTCALL
                                                          simp only [external_call,
                                                            builtin_or_external_sem,
                                                            hlookup] at EXTCALL
                                                          cases EXTCALL
                                                          rfl
                                                        · refine ⟨E0,
                                                            Returnstate retv
                                                              (Kcall optid tf te
                                                                tle tcont) m,
                                                            ?_⟩
                                                          apply
                                                            Clight.step_external_function
                                                          simp only [external_call,
                                                            builtin_or_external_sem,
                                                            hlookup]
                                                          exact
                                                            known_builtin_sem_intro
                                                              vargs retv m hsem
                                                        · intro st_tgt' STEP
                                                          cases STEP
                                                          rename_i vres tr' m''
                                                            EXTCALL
                                                          simp only [external_call,
                                                            builtin_or_external_sem,
                                                            hlookup] at EXTCALL
                                                          cases EXTCALL
                                                          rename_i HSEM_TGT
                                                          have HRETV :
                                                              tr' = retv :=
                                                            Option.some.inj
                                                              (HSEM_TGT.symm.trans
                                                                hsem)
                                                          subst tr'
                                                          apply _sim._sim_intro
                                                          apply
                                                            sim_def.sim_noevent_tgt
                                                          · intro tr st_tgt' STEP
                                                            cases STEP <;> rfl
                                                          · exact ⟨E0,
                                                              State tf Sskip tcont
                                                                te
                                                                (set_opttemp optid
                                                                  retv tle) m,
                                                              Clight.step_returnstate
                                                                retv optid tf te tle
                                                                tcont m⟩
                                                          · intro st_tgt' STEP
                                                            cases STEP
                                                            apply _sim._sim_intro
                                                            apply
                                                              sim_def.sim_progress
                                                            right
                                                            apply CIH
                                                            refine ⟨rfl, rfl, ?_⟩
                                                            apply
                                                              match_states.match_states_intro
                                                                res tf pstate e te
                                                                (set_opttemp_alist
                                                                  optid retv le)
                                                                (set_opttemp optid
                                                                  retv tle)
                                                                Sskip m tcont th
                                                                tcont_head opttail ktr
                                                            · exact
                                                                match_genv.match_genv_intro
                                                                  WFSK MSYM ELEM
                                                                  MSYMREV
                                                            · exact MCE
                                                            · exact ME
                                                            · apply match_update_le
                                                              exact ML
                                                            · exact WF
                                                            · exact PSTATE
                                                            · exact WFMS
                                                            · exact WFPUBLIC
                                                            · exact DCONT
                                                            · exact MCONT
                                                            · unfold compile_funbody
                                                                interp_runtime_env
                                                              rw [itreeS.bind_bind]
                                                              exact H
                                            | EF_vload chunk =>
                                                rcases HASFUN with
                                                  ⟨SALLOC, SFREE, LOAD, STORE,
                                                    MEMCPY, SUBPTR, CMPPTR,
                                                    NONNULL, MALLOC, FREE,
                                                    CAPTURE, GETPTR⟩
                                                apply step_vload
                                                  (Γ := Γ) («Σ» := «Σ»)
                                                  (α := α) (β := β) (τ := τ)
                                                  (prog := prog) (r := rr)
                                                  (ms := ms) (m := m)
                                                  (pstate := pstate)
                                                  (thl := th) (k := tcont)
                                                  (WF := WF) (PSTATE := PSTATE)
                                                  (FFIND := GETPTR)
                                                  (LFIND := LOAD) (sgenv := sk)
                                                  (publics := publics) (tf := tf)
                                                  (te := te) (tle := tle)
                                                  (oid := optid) (chunk := chunk)
                                                  (vl := vargs)
                                                · exact
                                                    match_genv.match_genv_intro
                                                      WFSK MSYM ELEM MSYMREV
                                                · exact WFPUBLIC
                                                · exact ⟨targs, tres, cc,
                                                    Or.inl rfl⟩
                                                · exact H
                                                · intro retv th' THMATCH'
                                                  normalize
                                                  unfold compile_funbody
                                                    at THMATCH'
                                                  rw [SimLEM.pull_tau]
                                                    at THMATCH'
                                                  get_tau
                                                  apply paco4_fold
                                                  apply _sim._sim_intro
                                                  apply sim_def.sim_progress
                                                  right
                                                  apply CIH
                                                  refine ⟨rfl, rfl, ?_⟩
                                                  apply
                                                    match_states.match_states_intro
                                                      res tf pstate e te
                                                      (set_opttemp_alist optid
                                                        retv le)
                                                      (set_opttemp optid retv
                                                        tle)
                                                      Sskip m tcont th
                                                      tcont_head opttail ktr
                                                  · exact
                                                      match_genv.match_genv_intro
                                                        WFSK MSYM ELEM MSYMREV
                                                  · exact MCE
                                                  · exact ME
                                                  · apply match_update_le
                                                    exact ML
                                                  · exact WF
                                                  · exact PSTATE
                                                  · exact WFMS
                                                  · exact WFPUBLIC
                                                  · exact DCONT
                                                  · exact MCONT
                                                  · unfold compile_funbody
                                                      interp_runtime_env
                                                    rw [itreeS.bind_bind]
                                                    exact H
                                            | EF_vstore chunk =>
                                                rcases HASFUN with
                                                  ⟨SALLOC, SFREE, LOAD, STORE,
                                                    MEMCPY, SUBPTR, CMPPTR,
                                                    NONNULL, MALLOC, FREE,
                                                    CAPTURE, GETPTR⟩
                                                apply step_vstore
                                                  (Γ := Γ) («Σ» := «Σ»)
                                                  (α := α) (β := β) (τ := τ)
                                                  (prog := prog) (r := rr)
                                                  (ms := ms) (m := m)
                                                  (pstate := pstate)
                                                  (thl := th) (k := tcont)
                                                  (WF := WF) (PSTATE := PSTATE)
                                                  (FFIND := GETPTR)
                                                  (SFIND := STORE) (sgenv := sk)
                                                  (publics := publics) (tf := tf)
                                                  (te := te) (tle := tle)
                                                  (oid := optid) (chunk := chunk)
                                                  (vl := vargs)
                                                · exact
                                                    match_genv.match_genv_intro
                                                      WFSK MSYM ELEM MSYMREV
                                                · exact WFPUBLIC
                                                · exact ⟨targs, tres, cc,
                                                    Or.inl rfl⟩
                                                · exact H
                                                · intro retv m' th' THMATCH'
                                                  normalize
                                                  unfold compile_funbody
                                                    at THMATCH'
                                                  rw [SimLEM.pull_tau]
                                                    at THMATCH'
                                                  get_tau
                                                  apply paco4_fold
                                                  apply _sim._sim_intro
                                                  apply sim_def.sim_progress
                                                  right
                                                  apply CIH
                                                  refine ⟨rfl, rfl, ?_⟩
                                                  apply
                                                    match_states.match_states_intro
                                                      res tf
                                                      (Iris.Std.insert pstate
                                                        MemI.v_mem
                                                        (some
                                                          ((m' : mem)↑ :
                                                            Any.t)))
                                                      e te
                                                      (set_opttemp_alist optid
                                                        retv le)
                                                      (set_opttemp optid retv
                                                        tle)
                                                      Sskip m' tcont th
                                                      tcont_head opttail ktr
                                                  · exact
                                                      match_genv.match_genv_intro
                                                        WFSK MSYM ELEM MSYMREV
                                                  · exact MCE
                                                  · exact ME
                                                  · apply match_update_le
                                                    exact ML
                                                  · apply
                                                      Iris.Std.LawfulPartialMap.all_insert
                                                    · exact ⟨_, rfl⟩
                                                    · exact WF
                                                  · exact Iris.Std.lookup_insert
                                                  · exact WFMS
                                                  · exact WFPUBLIC
                                                  · exact DCONT
                                                  · exact MCONT
                                                  · unfold compile_funbody
                                                      interp_runtime_env
                                                    rw [itreeS.bind_bind]
                                                    exact H
                                            | EF_malloc =>
                                                rcases HASFUN with
                                                  ⟨SALLOC, SFREE, LOAD, STORE,
                                                    MEMCPY, SUBPTR, CMPPTR,
                                                    NONNULL, MALLOC, FREE,
                                                    CAPTURE, GETPTR⟩
                                                apply step_malloc
                                                  (Γ := Γ) («Σ» := «Σ»)
                                                  (α := α) (β := β) (τ := τ)
                                                  (res := res)
                                                  (L := Clight.semantics2 prog)
                                                  (r := rr) (ms := ms)
                                                  (tge :=
                                                    (Clight.globalenv prog).genv_genv)
                                                  (m := m)
                                                  (pstate := pstate)
                                                  (thl := th) (WF := WF)
                                                  (PSTATE := PSTATE)
                                                  (FFIND := MALLOC)
                                                  (vl := vargs)
                                                · exact H
                                                · intro m' blk th' EXT THMATCH'
                                                  normalize
                                                  unfold compile_funbody
                                                    at THMATCH'
                                                  rw [SimLEM.pull_tau]
                                                    at THMATCH'
                                                  get_tau
                                                  apply paco4_fold
                                                  apply _sim._sim_intro
                                                  apply sim_def.sim_noevent_tgt
                                                  · intro tr st_tgt' STEP
                                                    cases STEP
                                                    rename_i vres tr' m'' EXTCALL
                                                    simp only [external_call]
                                                      at EXTCALL
                                                    cases EXTCALL
                                                    rfl
                                                  · refine ⟨E0,
                                                      Returnstate
                                                        (Vptr blk Ptrofs.zero)
                                                        (Kcall optid tf te tle
                                                          tcont) m',
                                                      ?_⟩
                                                    apply
                                                      Clight.step_external_function
                                                    simpa only [external_call, Clight.semantics2]
                                                      using EXT
                                                  · intro st_tgt' STEP
                                                    cases STEP
                                                    rename_i vres tr' m'' EXTCALL
                                                    simp only [external_call]
                                                      at EXTCALL
                                                    cases EXT
                                                    rename_i sz_src m_alloc_src
                                                      ALLOC_SRC STORE_SRC
                                                    generalize HARGS :
                                                        [Vptrofs sz_src] =
                                                          vargs_tgt
                                                      at EXTCALL
                                                    cases EXTCALL
                                                    rename_i sz_tgt m_alloc_tgt
                                                      blk_tgt ALLOC_TGT STORE_TGT
                                                    have HVAL :
                                                        Vptrofs sz_src =
                                                          Vptrofs sz_tgt :=
                                                      (List.cons.inj HARGS).1
                                                    have HSZ :
                                                        sz_tgt = sz_src := by
                                                      unfold Vptrofs at HVAL
                                                      cases hptr : Archi.ptr64 with
                                                      | false =>
                                                          simp only [hptr,
                                                            Bool.false_eq_true,
                                                            ite_false] at HVAL
                                                          injection HVAL with HINT
                                                          rw [←
                                                            Ptrofs.of_int_to_int
                                                              sz_tgt hptr,
                                                            ←
                                                            Ptrofs.of_int_to_int
                                                              sz_src hptr]
                                                          rw [HINT]
                                                      | true =>
                                                          simp only [hptr,
                                                            ite_true] at HVAL
                                                          injection HVAL with HINT
                                                          rw [←
                                                            Ptrofs.of_int64_to_int64
                                                              sz_tgt hptr,
                                                            ←
                                                            Ptrofs.of_int64_to_int64
                                                              sz_src hptr]
                                                          rw [HINT]
                                                    subst sz_tgt
                                                    have HALLOC :
                                                        (m_alloc_tgt, blk_tgt) =
                                                          (m_alloc_src, blk) :=
                                                      ALLOC_TGT.symm.trans
                                                        ALLOC_SRC
                                                    have HMALLOC :
                                                        m_alloc_tgt =
                                                          m_alloc_src :=
                                                      (Prod.mk.inj HALLOC).1
                                                    have HBLK_TGT :
                                                        blk_tgt = blk :=
                                                      (Prod.mk.inj HALLOC).2
                                                    subst m_alloc_tgt
                                                    subst blk_tgt
                                                    have HMFINAL : m'' = m' :=
                                                      Option.some.inj
                                                        (STORE_TGT.symm.trans
                                                          STORE_SRC)
                                                    subst m''
                                                    apply _sim._sim_intro
                                                    apply
                                                      sim_def.sim_noevent_tgt
                                                    · intro tr st_tgt' STEP
                                                      cases STEP <;> rfl
                                                    · exact ⟨E0,
                                                        State tf Sskip tcont te
                                                          (set_opttemp optid
                                                            (Vptr blk
                                                              Ptrofs.zero) tle)
                                                          m',
                                                        Clight.step_returnstate
                                                          (Vptr blk Ptrofs.zero)
                                                          optid tf te tle tcont
                                                          m'⟩
                                                    · intro st_tgt' STEP
                                                      cases STEP
                                                      apply _sim._sim_intro
                                                      apply
                                                        sim_def.sim_progress
                                                      right
                                                      apply CIH
                                                      refine ⟨rfl, rfl, ?_⟩
                                                      apply
                                                        match_states.match_states_intro
                                                          res tf
                                                          (Iris.Std.insert pstate
                                                            MemI.v_mem
                                                            (some
                                                              ((m' : mem)↑ :
                                                                Any.t)))
                                                          e te
                                                          (set_opttemp_alist
                                                            optid
                                                            (Vptr blk
                                                              Ptrofs.zero) le)
                                                          (set_opttemp optid
                                                            (Vptr blk
                                                              Ptrofs.zero) tle)
                                                          Sskip m' tcont th
                                                          tcont_head opttail ktr
                                                      · exact
                                                          match_genv.match_genv_intro
                                                            WFSK MSYM ELEM
                                                            MSYMREV
                                                      · exact MCE
                                                      · exact ME
                                                      · apply match_update_le
                                                        exact ML
                                                      · apply
                                                          Iris.Std.LawfulPartialMap.all_insert
                                                        · exact ⟨_, rfl⟩
                                                        · exact WF
                                                      · exact
                                                          Iris.Std.lookup_insert
                                                      · exact WFMS
                                                      · exact WFPUBLIC
                                                      · exact DCONT
                                                      · exact MCONT
                                                      · unfold compile_funbody
                                                          interp_runtime_env
                                                        rw [itreeS.bind_bind]
                                                        exact H
                                            | EF_free =>
                                                rcases HASFUN with
                                                  ⟨SALLOC, SFREE, LOAD, STORE,
                                                    MEMCPY, SUBPTR, CMPPTR,
                                                    NONNULL, MALLOC, FREE,
                                                    CAPTURE, GETPTR⟩
                                                apply step_free
                                                  (Γ := Γ) («Σ» := «Σ»)
                                                  (α := α) (β := β) (τ := τ)
                                                  (res := res)
                                                  (L := Clight.semantics2 prog)
                                                  (r := rr) (ms := ms)
                                                  (tge :=
                                                    (Clight.globalenv prog).genv_genv)
                                                  (m := m)
                                                  (pstate := pstate)
                                                  (thl := th) (WF := WF)
                                                  (PSTATE := PSTATE)
                                                  (FFIND := FREE)
                                                  (vl := vargs)
                                                · exact H
                                                · intro vres m' th' EXT THMATCH'
                                                  normalize
                                                  unfold compile_funbody
                                                    at THMATCH'
                                                  rw [SimLEM.pull_tau]
                                                    at THMATCH'
                                                  get_tau
                                                  apply paco4_fold
                                                  apply _sim._sim_intro
                                                  apply sim_def.sim_noevent_tgt
                                                  · intro tr st_tgt' STEP
                                                    cases STEP
                                                    rename_i vres' tr' m''
                                                      EXTCALL
                                                    simp only [external_call]
                                                      at EXTCALL
                                                    cases EXTCALL <;> rfl
                                                  · refine ⟨E0,
                                                      Returnstate vres
                                                        (Kcall optid tf te tle
                                                          tcont) m',
                                                      ?_⟩
                                                    apply
                                                      Clight.step_external_function
                                                    simpa only [external_call, Clight.semantics2]
                                                      using EXT
                                                  · intro st_tgt' STEP
                                                    cases STEP
                                                    rename_i vres_tgt tr' m_tgt
                                                      EXTCALL
                                                    simp only [external_call]
                                                      at EXTCALL
                                                    cases EXT
                                                    · rename_i b_src lo_src
                                                        sz_src addr_src POSITIVE_SRC
                                                        TOPTR_SRC LOAD_SRC
                                                        FREE_SRC
                                                      generalize HARGS :
                                                          [addr_src] = args_tgt
                                                        at EXTCALL
                                                      cases EXTCALL
                                                      · rename_i b_tgt lo_tgt
                                                          sz_tgt addr_tgt
                                                          POSITIVE_TGT TOPTR_TGT
                                                          LOAD_TGT FREE_TGT
                                                        have HADDR :
                                                            addr_src = addr_tgt :=
                                                          (List.cons.inj HARGS).1
                                                        subst addr_tgt
                                                        have HPTR :
                                                            Vptr b_tgt lo_tgt =
                                                              Vptr b_src lo_src :=
                                                          Option.some.inj
                                                            (TOPTR_TGT.symm.trans
                                                              TOPTR_SRC)
                                                        injection HPTR with
                                                          HBLK_TGT HOFS_TGT
                                                        subst b_tgt
                                                        subst lo_tgt
                                                        have HVAL :
                                                            Vptrofs sz_src =
                                                              Vptrofs sz_tgt :=
                                                          Option.some.inj
                                                            (LOAD_SRC.symm.trans
                                                              LOAD_TGT)
                                                        have HSZ :
                                                            sz_tgt = sz_src := by
                                                          unfold Vptrofs at HVAL
                                                          cases hptr :
                                                              Archi.ptr64 with
                                                          | false =>
                                                              simp only [hptr,
                                                                Bool.false_eq_true,
                                                                ite_false] at HVAL
                                                              injection HVAL with
                                                                HINT
                                                              rw [←
                                                                Ptrofs.of_int_to_int
                                                                  sz_tgt hptr,
                                                                ←
                                                                Ptrofs.of_int_to_int
                                                                  sz_src hptr]
                                                              rw [HINT]
                                                          | true =>
                                                              simp only [hptr,
                                                                ite_true] at HVAL
                                                              injection HVAL with
                                                                HINT
                                                              rw [←
                                                                Ptrofs.of_int64_to_int64
                                                                  sz_tgt hptr,
                                                                ←
                                                                Ptrofs.of_int64_to_int64
                                                                  sz_src hptr]
                                                              rw [HINT]
                                                        subst sz_tgt
                                                        have HMFINAL :
                                                            m_tgt = m' :=
                                                          Option.some.inj
                                                            (FREE_TGT.symm.trans
                                                              FREE_SRC)
                                                        subst m_tgt
                                                        apply _sim._sim_intro
                                                        apply
                                                          sim_def.sim_noevent_tgt
                                                        · intro tr st_tgt' STEP
                                                          cases STEP <;> rfl
                                                        · exact ⟨E0,
                                                            State tf Sskip tcont
                                                              te
                                                              (set_opttemp optid
                                                                Vundef tle) m',
                                                            Clight.step_returnstate
                                                              Vundef optid tf te
                                                              tle tcont m'⟩
                                                        · intro st_tgt' STEP
                                                          cases STEP
                                                          apply _sim._sim_intro
                                                          apply
                                                            sim_def.sim_progress
                                                          right
                                                          apply CIH
                                                          refine ⟨rfl, rfl, ?_⟩
                                                          apply
                                                            match_states.match_states_intro
                                                              res tf
                                                              (Iris.Std.insert
                                                                pstate MemI.v_mem
                                                                (some
                                                                  ((m' : mem)↑ :
                                                                    Any.t)))
                                                              e te
                                                              (set_opttemp_alist
                                                                optid Vundef le)
                                                              (set_opttemp optid
                                                                Vundef tle)
                                                              Sskip m' tcont th
                                                              tcont_head opttail
                                                              ktr
                                                          · exact
                                                              match_genv.match_genv_intro
                                                                WFSK MSYM ELEM
                                                                MSYMREV
                                                          · exact MCE
                                                          · exact ME
                                                          · apply match_update_le
                                                            exact ML
                                                          · apply
                                                              Iris.Std.LawfulPartialMap.all_insert
                                                            · exact ⟨_, rfl⟩
                                                            · exact WF
                                                          · exact
                                                              Iris.Std.lookup_insert
                                                          · exact WFMS
                                                          · exact WFPUBLIC
                                                          · exact DCONT
                                                          · exact MCONT
                                                          · unfold compile_funbody
                                                              interp_runtime_env
                                                            rw [itreeS.bind_bind]
                                                            exact H
                                                      · have HADDR :
                                                            addr_src = Vnullptr :=
                                                          (List.cons.inj HARGS).1
                                                        subst addr_src
                                                        cases hptr :
                                                            Archi.ptr64 with
                                                        | false =>
                                                            have HEQ :
                                                                Int.eq Int.zero
                                                                    Int.zero =
                                                                  true := by
                                                              simp [Int.eq,
                                                                wordEq]
                                                            simp only [Mem.to_ptr,
                                                              Vnullptr, hptr,
                                                              Bool.false_eq_true,
                                                              ite_false,
                                                              Bool.not_false,
                                                              ite_true, HEQ]
                                                              at TOPTR_SRC
                                                            cases TOPTR_SRC
                                                        | true =>
                                                            simp only [Mem.to_ptr,
                                                              Vnullptr, hptr,
                                                              ite_true,
                                                              Int64.eq_true]
                                                              at TOPTR_SRC
                                                            cases TOPTR_SRC
                                                    · generalize HARGS :
                                                          [Vnullptr] = args_tgt
                                                        at EXTCALL
                                                      cases EXTCALL
                                                      · rename_i b_tgt lo_tgt
                                                          sz_tgt addr_tgt
                                                          POSITIVE_TGT TOPTR_TGT
                                                          LOAD_TGT FREE_TGT
                                                        have HADDR :
                                                            Vnullptr = addr_tgt :=
                                                          (List.cons.inj HARGS).1
                                                        subst addr_tgt
                                                        cases hptr :
                                                            Archi.ptr64 with
                                                        | false =>
                                                            have HEQ :
                                                                Int.eq Int.zero
                                                                    Int.zero =
                                                                  true := by
                                                              simp [Int.eq,
                                                                wordEq]
                                                            simp only [Mem.to_ptr,
                                                              Vnullptr, hptr,
                                                              Bool.false_eq_true,
                                                              ite_false,
                                                              Bool.not_false,
                                                              ite_true, HEQ]
                                                              at TOPTR_TGT
                                                            cases TOPTR_TGT
                                                        | true =>
                                                            simp only [Mem.to_ptr,
                                                              Vnullptr, hptr,
                                                              ite_true,
                                                              Int64.eq_true]
                                                              at TOPTR_TGT
                                                            cases TOPTR_TGT
                                                      · apply _sim._sim_intro
                                                        apply
                                                          sim_def.sim_noevent_tgt
                                                        · intro tr st_tgt' STEP
                                                          cases STEP <;> rfl
                                                        · exact ⟨E0,
                                                            State tf Sskip tcont
                                                              te
                                                              (set_opttemp optid
                                                                Vundef tle) m,
                                                            Clight.step_returnstate
                                                              Vundef optid tf te
                                                              tle tcont m⟩
                                                        · intro st_tgt' STEP
                                                          cases STEP
                                                          apply _sim._sim_intro
                                                          apply
                                                            sim_def.sim_progress
                                                          right
                                                          apply CIH
                                                          refine ⟨rfl, rfl, ?_⟩
                                                          apply
                                                            match_states.match_states_intro
                                                              res tf
                                                              (Iris.Std.insert
                                                                pstate MemI.v_mem
                                                                (some
                                                                  ((m : mem)↑ :
                                                                    Any.t)))
                                                              e te
                                                              (set_opttemp_alist
                                                                optid Vundef le)
                                                              (set_opttemp optid
                                                                Vundef tle)
                                                              Sskip m tcont th
                                                              tcont_head opttail
                                                              ktr
                                                          · exact
                                                              match_genv.match_genv_intro
                                                                WFSK MSYM ELEM
                                                                MSYMREV
                                                          · exact MCE
                                                          · exact ME
                                                          · apply match_update_le
                                                            exact ML
                                                          · apply
                                                              Iris.Std.LawfulPartialMap.all_insert
                                                            · exact ⟨_, rfl⟩
                                                            · exact WF
                                                          · exact
                                                              Iris.Std.lookup_insert
                                                          · exact WFMS
                                                          · exact WFPUBLIC
                                                          · exact DCONT
                                                          · exact MCONT
                                                          · unfold compile_funbody
                                                              interp_runtime_env
                                                            rw [itreeS.bind_bind]
                                                            exact H
                                            | EF_memcpy sz al =>
                                                rcases HASFUN with
                                                  ⟨SALLOC, SFREE, LOAD, STORE,
                                                    MEMCPY, SUBPTR, CMPPTR,
                                                    NONNULL, MALLOC, FREE,
                                                    CAPTURE, GETPTR⟩
                                                apply step_memcpy
                                                  (Γ := Γ) («Σ» := «Σ»)
                                                  (α := α) (β := β) (τ := τ)
                                                  (res := res)
                                                  (L := Clight.semantics2 prog)
                                                  (r := rr) (ms := ms)
                                                  (tge := Genv.to_senv
                                                    (Clight.globalenv prog).genv_genv)
                                                  (m := m)
                                                  (pstate := pstate)
                                                  (thl := th) (WF := WF)
                                                  (PSTATE := PSTATE)
                                                  (FFIND := MEMCPY)
                                                  (al := al) (sz := sz)
                                                  (vl := vargs)
                                                · exact H
                                                · intro m' th' EXT THMATCH'
                                                  normalize
                                                  unfold compile_funbody
                                                    at THMATCH'
                                                  rw [SimLEM.pull_tau]
                                                    at THMATCH'
                                                  get_tau
                                                  apply paco4_fold
                                                  apply _sim._sim_intro
                                                  apply sim_def.sim_noevent_tgt
                                                  · intro tr st_tgt' STEP
                                                    cases STEP
                                                    rename_i vres' tr' m''
                                                      EXTCALL
                                                    simp only [external_call]
                                                      at EXTCALL
                                                    cases EXTCALL <;> rfl
                                                  · refine ⟨E0,
                                                      Returnstate Vundef
                                                        (Kcall optid tf te tle
                                                          tcont) m',
                                                      ?_⟩
                                                    apply
                                                      Clight.step_external_function
                                                    simpa only [external_call, Clight.semantics2]
                                                      using EXT
                                                  · intro st_tgt' STEP
                                                    cases STEP
                                                    rename_i vres_tgt tr' m_tgt
                                                      EXTCALL
                                                    simp only [external_call]
                                                      at EXTCALL
                                                    cases EXT
                                                    · rename_i bdst_src odst_src
                                                        bsrc_src osrc_src bytes_src
                                                        addr_src addr'_src SZ_SRC
                                                        ALIGN_SRC NONNEG_SRC
                                                        SIZE_ALIGNED_SRC
                                                        SRC_ALIGNED_SRC
                                                        DST_ALIGNED_SRC
                                                        DISJOINT_SRC TOPTR1_SRC
                                                        TOPTR2_SRC LOAD_SRC
                                                        STORE_SRC
                                                      cases EXTCALL
                                                      · rename_i bdst_tgt odst_tgt
                                                          bsrc_tgt osrc_tgt
                                                          bytes_tgt SZ_TGT
                                                          ALIGN_TGT NONNEG_TGT
                                                          SIZE_ALIGNED_TGT
                                                          SRC_ALIGNED_TGT
                                                          DST_ALIGNED_TGT
                                                          DISJOINT_TGT LOAD_TGT
                                                          TOPTR1_TGT TOPTR2_TGT
                                                          STORE_TGT
                                                        have HDSTPTR :
                                                            Vptr bdst_tgt
                                                                odst_tgt =
                                                              Vptr bdst_src
                                                                odst_src :=
                                                          Option.some.inj
                                                            (TOPTR1_TGT.symm.trans
                                                              TOPTR1_SRC)
                                                        injection HDSTPTR with
                                                          HBDST HODST
                                                        subst bdst_tgt
                                                        subst odst_tgt
                                                        have HSRCPTR :
                                                            Vptr bsrc_tgt
                                                                osrc_tgt =
                                                              Vptr bsrc_src
                                                                osrc_src :=
                                                          Option.some.inj
                                                            (TOPTR2_TGT.symm.trans
                                                              TOPTR2_SRC)
                                                        injection HSRCPTR with
                                                          HBSRC HOSRC
                                                        subst bsrc_tgt
                                                        subst osrc_tgt
                                                        have HBYTES :
                                                            bytes_tgt =
                                                              bytes_src :=
                                                          Option.some.inj
                                                            (LOAD_TGT.symm.trans
                                                              LOAD_SRC)
                                                        subst bytes_tgt
                                                        have HMFINAL :
                                                            m_tgt = m' :=
                                                          Option.some.inj
                                                            (STORE_TGT.symm.trans
                                                              STORE_SRC)
                                                        subst m_tgt
                                                        apply _sim._sim_intro
                                                        apply
                                                          sim_def.sim_noevent_tgt
                                                        · intro tr st_tgt' STEP
                                                          cases STEP <;> rfl
                                                        · exact ⟨E0,
                                                            State tf Sskip tcont
                                                              te
                                                              (set_opttemp optid
                                                                Vundef tle) m',
                                                            Clight.step_returnstate
                                                              Vundef optid tf te
                                                              tle tcont m'⟩
                                                        · intro st_tgt' STEP
                                                          cases STEP
                                                          apply _sim._sim_intro
                                                          apply
                                                            sim_def.sim_progress
                                                          right
                                                          apply CIH
                                                          refine ⟨rfl, rfl, ?_⟩
                                                          apply
                                                            match_states.match_states_intro
                                                              res tf
                                                              (Iris.Std.insert
                                                                pstate MemI.v_mem
                                                                (some
                                                                  ((m' : mem)↑ :
                                                                    Any.t)))
                                                              e te
                                                              (set_opttemp_alist
                                                                optid Vundef le)
                                                              (set_opttemp optid
                                                                Vundef tle)
                                                              Sskip m' tcont th
                                                              tcont_head opttail
                                                              ktr
                                                          · exact
                                                              match_genv.match_genv_intro
                                                                WFSK MSYM ELEM
                                                                MSYMREV
                                                          · exact MCE
                                                          · exact ME
                                                          · apply match_update_le
                                                            exact ML
                                                          · apply
                                                              Iris.Std.LawfulPartialMap.all_insert
                                                            · exact ⟨_, rfl⟩
                                                            · exact WF
                                                          · exact
                                                              Iris.Std.lookup_insert
                                                          · exact WFMS
                                                          · exact WFPUBLIC
                                                          · exact DCONT
                                                          · exact MCONT
                                                          · unfold compile_funbody
                                                              interp_runtime_env
                                                            rw [itreeS.bind_bind]
                                                            exact H
                                                      · rename_i SZ_TGT
                                                        subst sz
                                                        exact
                                                          (lt_irrefl (0 : ℤ)
                                                            SZ_SRC).elim
                                                    · rename_i addr_src addr'_src
                                                        SZ_SRC
                                                      cases EXTCALL
                                                      · rename_i bdst_tgt odst_tgt
                                                          bsrc_tgt osrc_tgt
                                                          bytes_tgt SZ_TGT
                                                          ALIGN_TGT NONNEG_TGT
                                                          SIZE_ALIGNED_TGT
                                                          SRC_ALIGNED_TGT
                                                          DST_ALIGNED_TGT
                                                          DISJOINT_TGT LOAD_TGT
                                                          TOPTR1_TGT TOPTR2_TGT
                                                          STORE_TGT
                                                        subst sz
                                                        exact
                                                          (lt_irrefl (0 : ℤ)
                                                            SZ_TGT).elim
                                                      · apply _sim._sim_intro
                                                        apply
                                                          sim_def.sim_noevent_tgt
                                                        · intro tr st_tgt' STEP
                                                          cases STEP <;> rfl
                                                        · exact ⟨E0,
                                                            State tf Sskip tcont
                                                              te
                                                              (set_opttemp optid
                                                                Vundef tle) m,
                                                            Clight.step_returnstate
                                                              Vundef optid tf te
                                                              tle tcont m⟩
                                                        · intro st_tgt' STEP
                                                          cases STEP
                                                          apply _sim._sim_intro
                                                          apply
                                                            sim_def.sim_progress
                                                          right
                                                          apply CIH
                                                          refine ⟨rfl, rfl, ?_⟩
                                                          apply
                                                            match_states.match_states_intro
                                                              res tf
                                                              (Iris.Std.insert
                                                                pstate MemI.v_mem
                                                                (some
                                                                  ((m : mem)↑ :
                                                                    Any.t)))
                                                              e te
                                                              (set_opttemp_alist
                                                                optid Vundef le)
                                                              (set_opttemp optid
                                                                Vundef tle)
                                                              Sskip m tcont th
                                                              tcont_head opttail
                                                              ktr
                                                          · exact
                                                              match_genv.match_genv_intro
                                                                WFSK MSYM ELEM
                                                                MSYMREV
                                                          · exact MCE
                                                          · exact ME
                                                          · apply match_update_le
                                                            exact ML
                                                          · apply
                                                              Iris.Std.LawfulPartialMap.all_insert
                                                            · exact ⟨_, rfl⟩
                                                            · exact WF
                                                          · exact
                                                              Iris.Std.lookup_insert
                                                          · exact WFMS
                                                          · exact WFPUBLIC
                                                          · exact DCONT
                                                          · exact MCONT
                                                          · unfold compile_funbody
                                                              interp_runtime_env
                                                            rw [itreeS.bind_bind]
                                                            exact H
                                            | EF_annot kind txt annot_tys =>
                                                apply step_annot
                                                  (Γ := Γ) («Σ» := «Σ»)
                                                  (α := α) (β := β) (τ := τ)
                                                  (prog := prog) (r := rr)
                                                  (ms := ms) (m := m)
                                                  (pstate := pstate)
                                                  (thl := th) (k := tcont)
                                                  (WF := WF) (PSTATE := PSTATE)
                                                  (sgenv := sk)
                                                  (publics := publics) (tf := tf)
                                                  (te := te) (tle := tle)
                                                  (oid := optid) (vl := vargs)
                                                  (kind := kind) (txt := txt)
                                                  (tys := annot_tys)
                                                · exact
                                                    match_genv.match_genv_intro
                                                      WFSK MSYM ELEM MSYMREV
                                                · exact WFPUBLIC
                                                · exact ⟨targs, Or.inl
                                                    ⟨tres, cc, rfl⟩⟩
                                                · exact H
                                                · intro retv th' THMATCH'
                                                  normalize
                                                  unfold compile_funbody
                                                    at THMATCH'
                                                  rw [SimLEM.pull_tau]
                                                    at THMATCH'
                                                  get_tau
                                                  apply paco4_fold
                                                  apply _sim._sim_intro
                                                  apply sim_def.sim_progress
                                                  right
                                                  apply CIH
                                                  refine ⟨rfl, rfl, ?_⟩
                                                  apply
                                                    match_states.match_states_intro
                                                      res tf pstate e te
                                                      (set_opttemp_alist optid
                                                        retv le)
                                                      (set_opttemp optid retv
                                                        tle)
                                                      Sskip m tcont th
                                                      tcont_head opttail ktr
                                                  · exact
                                                      match_genv.match_genv_intro
                                                        WFSK MSYM ELEM MSYMREV
                                                  · exact MCE
                                                  · exact ME
                                                  · apply match_update_le
                                                    exact ML
                                                  · exact WF
                                                  · exact PSTATE
                                                  · exact WFMS
                                                  · exact WFPUBLIC
                                                  · exact DCONT
                                                  · exact MCONT
                                                  · unfold compile_funbody
                                                      interp_runtime_env
                                                    rw [itreeS.bind_bind]
                                                    exact H
                                            | EF_annot_val kind txt targ =>
                                                apply step_annot_val
                                                  (Γ := Γ) («Σ» := «Σ»)
                                                  (α := α) (β := β) (τ := τ)
                                                  (prog := prog) (r := rr)
                                                  (ms := ms) (m := m)
                                                  (pstate := pstate)
                                                  (thl := th) (k := tcont)
                                                  (WF := WF) (PSTATE := PSTATE)
                                                  (sgenv := sk)
                                                  (publics := publics) (tf := tf)
                                                  (te := te) (tle := tle)
                                                  (oid := optid) (vl := vargs)
                                                  (kind := kind) (txt := txt)
                                                  (ty := targ)
                                                · exact
                                                    match_genv.match_genv_intro
                                                      WFSK MSYM ELEM MSYMREV
                                                · exact WFPUBLIC
                                                · exact ⟨targs, Or.inl
                                                    ⟨tres, cc, rfl⟩⟩
                                                · exact H
                                                · intro retv th' THMATCH'
                                                  normalize
                                                  unfold compile_funbody
                                                    at THMATCH'
                                                  rw [SimLEM.pull_tau]
                                                    at THMATCH'
                                                  get_tau
                                                  apply paco4_fold
                                                  apply _sim._sim_intro
                                                  apply sim_def.sim_progress
                                                  right
                                                  apply CIH
                                                  refine ⟨rfl, rfl, ?_⟩
                                                  apply
                                                    match_states.match_states_intro
                                                      res tf pstate e te
                                                      (set_opttemp_alist optid
                                                        retv le)
                                                      (set_opttemp optid retv
                                                        tle)
                                                      Sskip m tcont th
                                                      tcont_head opttail ktr
                                                  · exact
                                                      match_genv.match_genv_intro
                                                        WFSK MSYM ELEM MSYMREV
                                                  · exact MCE
                                                  · exact ME
                                                  · apply match_update_le
                                                    exact ML
                                                  · exact WF
                                                  · exact PSTATE
                                                  · exact WFMS
                                                  · exact WFPUBLIC
                                                  · exact DCONT
                                                  · exact MCONT
                                                  · unfold compile_funbody
                                                      interp_runtime_env
                                                    rw [itreeS.bind_bind]
                                                    exact H
                                            | EF_inline_asm txt sig clb =>
                                                apply step_inline_asm
                                                  (Γ := Γ) («Σ» := «Σ»)
                                                  (α := α) (β := β) (τ := τ)
                                                  (prog := prog) (r := rr)
                                                  (ms := ms) (m := m)
                                                  (pstate := pstate)
                                                  (thl := th) (k := tcont)
                                                  (WF := WF) (PSTATE := PSTATE)
                                                  (tf := tf) (te := te)
                                                  (tle := tle) (oid := optid)
                                                  (txt := txt) (sig := sig)
                                                  (clb := clb) (vl := vargs)
                                                · exact ⟨targs, Or.inl
                                                    ⟨tres, cc, rfl⟩⟩
                                                · exact INLINE_AXIOM
                                                · exact H
                                                · intro m' retv th' THMATCH'
                                                  normalize
                                                  unfold compile_funbody
                                                    at THMATCH'
                                                  rw [SimLEM.pull_tau]
                                                    at THMATCH'
                                                  get_tau
                                                  apply paco4_fold
                                                  apply _sim._sim_intro
                                                  apply sim_def.sim_progress
                                                  right
                                                  apply CIH
                                                  refine ⟨rfl, rfl, ?_⟩
                                                  apply
                                                    match_states.match_states_intro
                                                      res tf
                                                      (Iris.Std.insert pstate
                                                        MemI.v_mem
                                                        (some
                                                          ((m' : mem)↑ :
                                                            Any.t)))
                                                      e te
                                                      (set_opttemp_alist optid
                                                        retv le)
                                                      (set_opttemp optid retv
                                                        tle)
                                                      Sskip m' tcont th
                                                      tcont_head opttail ktr
                                                  · exact
                                                      match_genv.match_genv_intro
                                                        WFSK MSYM ELEM MSYMREV
                                                  · exact MCE
                                                  · exact ME
                                                  · apply match_update_le
                                                    exact ML
                                                  · apply
                                                      Iris.Std.LawfulPartialMap.all_insert
                                                    · exact ⟨_, rfl⟩
                                                    · exact WF
                                                  · exact Iris.Std.lookup_insert
                                                  · exact WFMS
                                                  · exact WFPUBLIC
                                                  · exact DCONT
                                                  · exact MCONT
                                                  · unfold compile_funbody
                                                      interp_runtime_env
                                                    rw [itreeS.bind_bind]
                                                    exact H
                                            | EF_debug kind txt debug_targs =>
                                                simp only [_extcall_c] at H
                                                normalize
                                                unfold compile_funbody at H
                                                rw [SimLEM.pull_tau] at H
                                                get_tau
                                                apply paco4_fold
                                                apply _sim._sim_intro
                                                apply sim_def.sim_noevent_tgt
                                                · intro tr st_tgt' STEP
                                                  cases STEP
                                                  rename_i vres tr' m' EXTCALL
                                                  simp only [external_call]
                                                    at EXTCALL
                                                  cases EXTCALL
                                                  rfl
                                                · refine ⟨E0,
                                                    Returnstate Vundef
                                                      (Kcall optid tf te tle
                                                        tcont) m,
                                                    ?_⟩
                                                  apply
                                                    Clight.step_external_function
                                                  simp only [external_call]
                                                  exact
                                                    extcall_debug_sem_intro
                                                      vargs m
                                                · intro st_tgt' STEP
                                                  cases STEP
                                                  rename_i vres tr' m' EXTCALL
                                                  simp only [external_call]
                                                    at EXTCALL
                                                  cases EXTCALL
                                                  apply _sim._sim_intro
                                                  apply sim_def.sim_noevent_tgt
                                                  · intro tr st_tgt' STEP
                                                    cases STEP <;> rfl
                                                  · exact ⟨E0,
                                                      State tf Sskip tcont te
                                                        (set_opttemp optid
                                                          Vundef tle) m,
                                                      Clight.step_returnstate
                                                        Vundef optid tf te tle
                                                        tcont m⟩
                                                  · intro st_tgt' STEP
                                                    cases STEP
                                                    apply _sim._sim_intro
                                                    apply sim_def.sim_progress
                                                    right
                                                    apply CIH
                                                    refine ⟨rfl, rfl, ?_⟩
                                                    apply
                                                      match_states.match_states_intro
                                                        res tf pstate e te
                                                        (set_opttemp_alist optid
                                                          Vundef le)
                                                        (set_opttemp optid Vundef
                                                          tle)
                                                        Sskip m tcont th
                                                        tcont_head opttail ktr
                                                    · exact
                                                        match_genv.match_genv_intro
                                                          WFSK MSYM ELEM MSYMREV
                                                    · exact MCE
                                                    · exact ME
                                                    · apply match_update_le
                                                      exact ML
                                                    · exact WF
                                                    · exact PSTATE
                                                    · exact WFMS
                                                    · exact WFPUBLIC
                                                    · exact DCONT
                                                    · exact MCONT
                                                    · unfold compile_funbody
                                                        interp_runtime_env
                                                      rw [itreeS.bind_bind]
                                                      exact H
                                            | EF_capture =>
                                                rcases HASFUN with
                                                  ⟨SALLOC, SFREE, LOAD, STORE,
                                                    MEMCPY, SUBPTR, CMPPTR,
                                                    NONNULL, MALLOC, FREE,
                                                    CAPTURE, GETPTR⟩
                                                apply step_capture
                                                  (Γ := Γ) («Σ» := «Σ»)
                                                  (α := α) (β := β) (τ := τ)
                                                  (prog := prog) (r := rr)
                                                  (ms := ms)
                                                  (tge := Genv.to_senv
                                                    (Clight.globalenv prog).genv_genv)
                                                  (m := m) (k := tcont)
                                                  (pstate := pstate)
                                                  (thl := th) (WF := WF)
                                                  (PSTATE := PSTATE)
                                                  (FFIND := CAPTURE)
                                                  (vl := vargs) (oid := optid)
                                                  (tf := tf) (te := te)
                                                  (tle := tle)
                                                · exact ⟨targs, Or.inl
                                                    ⟨tres, cc, rfl⟩⟩
                                                · exact H
                                                · intro m' vres th' THMATCH'
                                                    EXT
                                                  normalize
                                                  unfold compile_funbody
                                                    at THMATCH'
                                                  rw [SimLEM.pull_tau]
                                                    at THMATCH'
                                                  get_tau
                                                  apply paco4_fold
                                                  apply _sim._sim_intro
                                                  apply sim_def.sim_progress
                                                  right
                                                  apply CIH
                                                  refine ⟨rfl, rfl, ?_⟩
                                                  apply
                                                    match_states.match_states_intro
                                                      res tf
                                                      (Iris.Std.insert pstate
                                                        MemI.v_mem
                                                        (some
                                                          ((m' : mem)↑ :
                                                            Any.t)))
                                                      e te
                                                      (set_opttemp_alist optid
                                                        vres le)
                                                      (set_opttemp optid vres
                                                        tle)
                                                      Sskip m' tcont th
                                                      tcont_head opttail ktr
                                                  · exact
                                                      match_genv.match_genv_intro
                                                        WFSK MSYM ELEM MSYMREV
                                                  · exact MCE
                                                  · exact ME
                                                  · apply match_update_le
                                                    exact ML
                                                  · apply
                                                      Iris.Std.LawfulPartialMap.all_insert
                                                    · exact ⟨_, rfl⟩
                                                    · exact WF
                                                  · exact Iris.Std.lookup_insert
                                                  · exact WFMS
                                                  · exact WFPUBLIC
                                                  · exact DCONT
                                                  · exact MCONT
                                                  · unfold compile_funbody
                                                      interp_runtime_env
                                                    rw [itreeS.bind_bind]
                                                    exact H
                                      · rename_i SKIP_OR_CONTINUE
                                        rcases SKIP_OR_CONTINUE with
                                          HCONTRA | HCONTRA <;>
                                          cases HCONTRA
                                      · rename_i SKIP_OR_BREAK
                                        rcases SKIP_OR_BREAK with
                                          HCONTRA | HCONTRA <;>
                                          cases HCONTRA
                                  · rw [ite_eq_right htype] at H
                                    unfold compile_funbody at H
                                    rw [himpossible_bind] at H
                                    apply SimLEM.kill_by_ub (Γ := Γ)
                                      («Σ» := «Σ») (α := α) (β := β)
                                      (τ := τ) (L := Clight.semantics2 prog)
                                      (X := Any.t) (r := rr) (scopes := [])
                                      (thl := th)
                                      (ktr := fun h => False.elim h)
                                      (ktr' := ktr)
                                    exact H
      | Sbuiltin optid ef tyargs args =>
          rw [itreeS.unfold_iter] at THMATCH
          simp only [handle_runtime_env] at THMATCH
          normalize
          use_lemma (step_eval_exprlist (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) res)
          rename_i b_eval_builtin vargs EVAL_ARGS
          normalize
          cases ef with
          | EF_external name sg =>
              apply step_extcall
                (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                (prog := prog) (r := rr) (ms := ms) (m := m)
                (pstate := pstate) (thl := th) (k := tcont)
                (WF := WF) (PSTATE := PSTATE) (tf := tf) (te := te)
                (tle := tle) (oid := optid) (fn := name) (sig := sg)
                (vl := vargs)
              · exact ⟨tyargs, Or.inr ⟨args, Or.inl rfl, EVAL_ARGS⟩⟩
              · exact EXTCALL_AXIOM
              · exact H
              · intro m' retv th' THMATCH'
                normalize
                unfold compile_funbody at THMATCH'
                rw [SimLEM.pull_tau] at THMATCH'
                get_tau
                apply paco4_fold
                apply _sim._sim_intro
                apply sim_def.sim_progress
                right
                apply CIH
                refine ⟨rfl, rfl, ?_⟩
                apply match_states.match_states_intro res tf
                  (Iris.Std.insert pstate MemI.v_mem
                    (some ((m' : mem)↑ : Any.t)))
                  e te (set_opttemp_alist optid retv le)
                  (set_opttemp optid retv tle) Sskip m' tcont th
                  tcont_head opttail ktr
                · exact MGE
                · exact MCE
                · exact ME
                · apply match_update_le
                  exact ML
                · apply Iris.Std.LawfulPartialMap.all_insert
                  · exact ⟨_, rfl⟩
                  · exact WF
                · exact Iris.Std.lookup_insert
                · exact WFMS
                · exact WFPUBLIC
                · exact DCONT
                · exact MCONT
                · unfold compile_funbody interp_runtime_env
                  rw [itreeS.bind_bind]
                  exact H
          | EF_builtin name sg =>
              cases hlookup : lookup_builtin_function name sg with
              | none =>
                  apply step_extcall
                    (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                    (prog := prog) (r := rr) (ms := ms) (m := m)
                    (pstate := pstate) (thl := th) (k := tcont)
                    (WF := WF) (PSTATE := PSTATE) (tf := tf) (te := te)
                    (tle := tle) (oid := optid) (fn := name) (sig := sg)
                    (vl := vargs)
                  · exact ⟨tyargs, Or.inr ⟨args,
                      Or.inr (Or.inl ⟨rfl, hlookup⟩), EVAL_ARGS⟩⟩
                  · exact EXTCALL_AXIOM
                  · simpa only [_extcall_c, hlookup] using H
                  · intro m' retv th' THMATCH'
                    normalize
                    unfold compile_funbody at THMATCH'
                    rw [SimLEM.pull_tau] at THMATCH'
                    get_tau
                    apply paco4_fold
                    apply _sim._sim_intro
                    apply sim_def.sim_progress
                    right
                    apply CIH
                    refine ⟨rfl, rfl, ?_⟩
                    apply match_states.match_states_intro res tf
                      (Iris.Std.insert pstate MemI.v_mem
                        (some ((m' : mem)↑ : Any.t)))
                      e te (set_opttemp_alist optid retv le)
                      (set_opttemp optid retv tle) Sskip m' tcont th
                      tcont_head opttail ktr
                    · exact MGE
                    · exact MCE
                    · exact ME
                    · apply match_update_le
                      exact ML
                    · apply Iris.Std.LawfulPartialMap.all_insert
                      · exact ⟨_, rfl⟩
                      · exact WF
                    · exact Iris.Std.lookup_insert
                    · exact WFMS
                    · exact WFPUBLIC
                    · exact DCONT
                    · exact MCONT
                    · unfold compile_funbody interp_runtime_env
                      rw [itreeS.bind_bind]
                      exact H
              | some bf =>
                  simp only [_extcall_c, hlookup] at H
                  cases hsem : builtin_function_sem bf vargs with
                  | none =>
                      rw [hsem] at H
                      unfold CRIS.unwrapU at H
                      dsimp only at H
                      unfold compile_funbody at H
                      rw [CRIS.impossibleU_bind] at H
                      apply SimLEM.kill_by_ub
                        (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                        (L := Clight.semantics2 prog) (X := Any.t)
                        (r := rr) (scopes := []) (thl := th)
                        (ktr := fun h => False.elim h) (ktr' := ktr)
                      exact H
                  | some retv =>
                      rw [hsem] at H
                      unfold CRIS.unwrapU at H
                      rw [itreeS.bind_ret_l] at H
                      normalize
                      unfold compile_funbody at H
                      rw [SimLEM.pull_tau] at H
                      get_tau
                      apply paco4_fold
                      apply _sim._sim_intro
                      apply sim_def.sim_noevent_tgt
                      · intro tr st_tgt' STEP
                        cases STEP
                        ·
                          rename_i vargs_tgt vres_tgt m_tgt
                            EVAL_ARGS_TGT EXTCALL
                          simp only [external_call,
                            builtin_or_external_sem, hlookup] at EXTCALL
                          cases EXTCALL
                          rfl
                        ·
                          rename_i s1 s2 k' SKIP_OR_CONTINUE
                          rcases SKIP_OR_CONTINUE with H | H <;> cases H
                        ·
                          rename_i k' SKIP_OR_BREAK
                          rcases SKIP_OR_BREAK with H | H <;> cases H
                      · refine ⟨E0,
                          State tf Sskip tcont te
                            (set_opttemp optid retv tle) m, ?_⟩
                        apply Clight.step_builtin
                        · exact EVAL_ARGS
                        · simp only [external_call,
                            builtin_or_external_sem, hlookup]
                          exact known_builtin_sem_intro vargs retv m hsem
                      · intro st_tgt' STEP
                        cases STEP
                        · rename_i vargs_tgt vres_tgt m_tgt
                            EVAL_ARGS_TGT EXTCALL
                          have HVARGS : vargs_tgt = vargs :=
                            Clight_eval_exprlist_determ args vargs_tgt vargs
                              (Clight.globalenv prog) te tle m tyargs
                              EVAL_ARGS_TGT EVAL_ARGS
                          subst vargs_tgt
                          simp only [external_call,
                            builtin_or_external_sem, hlookup] at EXTCALL
                          cases EXTCALL
                          rename_i HSEM_TGT
                          have HRETV : vres_tgt = retv :=
                            Option.some.inj (HSEM_TGT.symm.trans hsem)
                          subst vres_tgt
                          apply _sim._sim_intro
                          apply sim_def.sim_progress
                          right
                          apply CIH
                          refine ⟨rfl, rfl, ?_⟩
                          apply match_states.match_states_intro res tf pstate
                            e te (set_opttemp_alist optid retv le)
                            (set_opttemp optid retv tle) Sskip m tcont th
                            tcont_head opttail ktr
                          · exact MGE
                          · exact MCE
                          · exact ME
                          · apply match_update_le
                            exact ML
                          · exact WF
                          · exact PSTATE
                          · exact WFMS
                          · exact WFPUBLIC
                          · exact DCONT
                          · exact MCONT
                          · unfold compile_funbody interp_runtime_env
                            rw [itreeS.bind_bind]
                            exact H
                        · rename_i s1 s2 k' SKIP_OR_CONTINUE
                          rcases SKIP_OR_CONTINUE with H | H <;> cases H
                        · rename_i k' SKIP_OR_BREAK
                          rcases SKIP_OR_BREAK with H | H <;> cases H
          | EF_runtime name sg =>
              cases hlookup : lookup_builtin_function name sg with
              | none =>
                  apply step_extcall
                    (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                    (prog := prog) (r := rr) (ms := ms) (m := m)
                    (pstate := pstate) (thl := th) (k := tcont)
                    (WF := WF) (PSTATE := PSTATE) (tf := tf) (te := te)
                    (tle := tle) (oid := optid) (fn := name) (sig := sg)
                    (vl := vargs)
                  · exact ⟨tyargs, Or.inr ⟨args,
                      Or.inr (Or.inr ⟨rfl, hlookup⟩), EVAL_ARGS⟩⟩
                  · exact EXTCALL_AXIOM
                  · simpa only [_extcall_c, hlookup] using H
                  · intro m' retv th' THMATCH'
                    normalize
                    unfold compile_funbody at THMATCH'
                    rw [SimLEM.pull_tau] at THMATCH'
                    get_tau
                    apply paco4_fold
                    apply _sim._sim_intro
                    apply sim_def.sim_progress
                    right
                    apply CIH
                    refine ⟨rfl, rfl, ?_⟩
                    apply match_states.match_states_intro res tf
                      (Iris.Std.insert pstate MemI.v_mem
                        (some ((m' : mem)↑ : Any.t)))
                      e te (set_opttemp_alist optid retv le)
                      (set_opttemp optid retv tle) Sskip m' tcont th
                      tcont_head opttail ktr
                    · exact MGE
                    · exact MCE
                    · exact ME
                    · apply match_update_le
                      exact ML
                    · apply Iris.Std.LawfulPartialMap.all_insert
                      · exact ⟨_, rfl⟩
                      · exact WF
                    · exact Iris.Std.lookup_insert
                    · exact WFMS
                    · exact WFPUBLIC
                    · exact DCONT
                    · exact MCONT
                    · unfold compile_funbody interp_runtime_env
                      rw [itreeS.bind_bind]
                      exact H
              | some bf =>
                  simp only [_extcall_c, hlookup] at H
                  cases hsem : builtin_function_sem bf vargs with
                  | none =>
                      rw [hsem] at H
                      unfold CRIS.unwrapU at H
                      dsimp only at H
                      unfold compile_funbody at H
                      rw [CRIS.impossibleU_bind] at H
                      apply SimLEM.kill_by_ub
                        (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                        (L := Clight.semantics2 prog) (X := Any.t)
                        (r := rr) (scopes := []) (thl := th)
                        (ktr := fun h => False.elim h) (ktr' := ktr)
                      exact H
                  | some retv =>
                      rw [hsem] at H
                      unfold CRIS.unwrapU at H
                      rw [itreeS.bind_ret_l] at H
                      normalize
                      unfold compile_funbody at H
                      rw [SimLEM.pull_tau] at H
                      get_tau
                      apply paco4_fold
                      apply _sim._sim_intro
                      apply sim_def.sim_noevent_tgt
                      · intro tr st_tgt' STEP
                        cases STEP
                        ·
                          rename_i vargs_tgt vres_tgt m_tgt
                            EVAL_ARGS_TGT EXTCALL
                          simp only [external_call,
                            builtin_or_external_sem, hlookup] at EXTCALL
                          cases EXTCALL
                          rfl
                        ·
                          rename_i s1 s2 k' SKIP_OR_CONTINUE
                          rcases SKIP_OR_CONTINUE with H | H <;> cases H
                        ·
                          rename_i k' SKIP_OR_BREAK
                          rcases SKIP_OR_BREAK with H | H <;> cases H
                      · refine ⟨E0,
                          State tf Sskip tcont te
                            (set_opttemp optid retv tle) m, ?_⟩
                        apply Clight.step_builtin
                        · exact EVAL_ARGS
                        · simp only [external_call,
                            builtin_or_external_sem, hlookup]
                          exact known_builtin_sem_intro vargs retv m hsem
                      · intro st_tgt' STEP
                        cases STEP
                        · rename_i vargs_tgt vres_tgt m_tgt
                            EVAL_ARGS_TGT EXTCALL
                          have HVARGS : vargs_tgt = vargs :=
                            Clight_eval_exprlist_determ args vargs_tgt vargs
                              (Clight.globalenv prog) te tle m tyargs
                              EVAL_ARGS_TGT EVAL_ARGS
                          subst vargs_tgt
                          simp only [external_call,
                            builtin_or_external_sem, hlookup] at EXTCALL
                          cases EXTCALL
                          rename_i HSEM_TGT
                          have HRETV : vres_tgt = retv :=
                            Option.some.inj (HSEM_TGT.symm.trans hsem)
                          subst vres_tgt
                          apply _sim._sim_intro
                          apply sim_def.sim_progress
                          right
                          apply CIH
                          refine ⟨rfl, rfl, ?_⟩
                          apply match_states.match_states_intro res tf pstate
                            e te (set_opttemp_alist optid retv le)
                            (set_opttemp optid retv tle) Sskip m tcont th
                            tcont_head opttail ktr
                          · exact MGE
                          · exact MCE
                          · exact ME
                          · apply match_update_le
                            exact ML
                          · exact WF
                          · exact PSTATE
                          · exact WFMS
                          · exact WFPUBLIC
                          · exact DCONT
                          · exact MCONT
                          · unfold compile_funbody interp_runtime_env
                            rw [itreeS.bind_bind]
                            exact H
                        · rename_i s1 s2 k' SKIP_OR_CONTINUE
                          rcases SKIP_OR_CONTINUE with H | H <;> cases H
                        · rename_i k' SKIP_OR_BREAK
                          rcases SKIP_OR_BREAK with H | H <;> cases H
          | EF_vload chunk =>
              rcases HASFUN with
                ⟨SALLOC, SFREE, LOAD, STORE, MEMCPY, SUBPTR, CMPPTR,
                  NONNULL, MALLOC, FREE, CAPTURE, GETPTR⟩
              apply step_vload
                (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                (prog := prog) (r := rr) (ms := ms) (m := m)
                (pstate := pstate) (thl := th) (k := tcont)
                (WF := WF) (PSTATE := PSTATE) (FFIND := GETPTR)
                (LFIND := LOAD) (sgenv := sk) (publics := publics)
                (tf := tf) (te := te) (tle := tle) (oid := optid)
                (chunk := chunk) (vl := vargs)
              · exact MGE
              · exact WFPUBLIC
              · exact ⟨tyargs, Ctypes.Tvoid, cc_default,
                  Or.inr ⟨args, rfl, EVAL_ARGS⟩⟩
              · exact H
              · intro retv th' THMATCH'
                normalize
                unfold compile_funbody at THMATCH'
                rw [SimLEM.pull_tau] at THMATCH'
                get_tau
                apply paco4_fold
                apply _sim._sim_intro
                apply sim_def.sim_progress
                right
                apply CIH
                refine ⟨rfl, rfl, ?_⟩
                apply match_states.match_states_intro res tf pstate e te
                  (set_opttemp_alist optid retv le)
                  (set_opttemp optid retv tle) Sskip m tcont th
                  tcont_head opttail ktr
                · exact MGE
                · exact MCE
                · exact ME
                · apply match_update_le
                  exact ML
                · exact WF
                · exact PSTATE
                · exact WFMS
                · exact WFPUBLIC
                · exact DCONT
                · exact MCONT
                · unfold compile_funbody interp_runtime_env
                  rw [itreeS.bind_bind]
                  exact H
          | EF_vstore chunk =>
              rcases HASFUN with
                ⟨SALLOC, SFREE, LOAD, STORE, MEMCPY, SUBPTR, CMPPTR,
                  NONNULL, MALLOC, FREE, CAPTURE, GETPTR⟩
              apply step_vstore
                (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                (prog := prog) (r := rr) (ms := ms) (m := m)
                (pstate := pstate) (thl := th) (k := tcont)
                (WF := WF) (PSTATE := PSTATE) (FFIND := GETPTR)
                (SFIND := STORE) (sgenv := sk) (publics := publics)
                (tf := tf) (te := te) (tle := tle) (oid := optid)
                (chunk := chunk) (vl := vargs)
              · exact MGE
              · exact WFPUBLIC
              · exact ⟨tyargs, Ctypes.Tvoid, cc_default,
                  Or.inr ⟨args, rfl, EVAL_ARGS⟩⟩
              · exact H
              · intro retv m' th' THMATCH'
                normalize
                unfold compile_funbody at THMATCH'
                rw [SimLEM.pull_tau] at THMATCH'
                get_tau
                apply paco4_fold
                apply _sim._sim_intro
                apply sim_def.sim_progress
                right
                apply CIH
                refine ⟨rfl, rfl, ?_⟩
                apply match_states.match_states_intro res tf
                  (Iris.Std.insert pstate MemI.v_mem
                    (some ((m' : mem)↑ : Any.t)))
                  e te (set_opttemp_alist optid retv le)
                  (set_opttemp optid retv tle) Sskip m' tcont th
                  tcont_head opttail ktr
                · exact MGE
                · exact MCE
                · exact ME
                · apply match_update_le
                  exact ML
                · apply Iris.Std.LawfulPartialMap.all_insert
                  · exact ⟨_, rfl⟩
                  · exact WF
                · exact Iris.Std.lookup_insert
                · exact WFMS
                · exact WFPUBLIC
                · exact DCONT
                · exact MCONT
                · unfold compile_funbody interp_runtime_env
                  rw [itreeS.bind_bind]
                  exact H
          | EF_malloc =>
              rcases HASFUN with
                ⟨SALLOC, SFREE, LOAD, STORE, MEMCPY, SUBPTR, CMPPTR,
                  NONNULL, MALLOC, FREE, CAPTURE, GETPTR⟩
              apply step_malloc
                (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                (res := res) (L := Clight.semantics2 prog) (r := rr)
                (ms := ms) (tge := (Clight.globalenv prog).genv_genv)
                (m := m) (pstate := pstate) (thl := th) (WF := WF)
                (PSTATE := PSTATE) (FFIND := MALLOC) (vl := vargs)
              · exact H
              · intro m' blk th' EXT THMATCH'
                normalize
                unfold compile_funbody at THMATCH'
                rw [SimLEM.pull_tau] at THMATCH'
                get_tau
                apply paco4_fold
                apply _sim._sim_intro
                apply sim_def.sim_noevent_tgt
                · intro tr st_tgt' STEP
                  cases STEP
                  · rename_i vargs_tgt vres_tgt m_tgt
                      EVAL_ARGS_TGT EXTCALL
                    simp only [external_call] at EXTCALL
                    cases EXTCALL
                    rfl
                  · rename_i s1 s2 k' SKIP_OR_CONTINUE
                    rcases SKIP_OR_CONTINUE with H | H <;> cases H
                  · rename_i k' SKIP_OR_BREAK
                    rcases SKIP_OR_BREAK with H | H <;> cases H
                · refine ⟨E0,
                    State tf Sskip tcont te
                      (set_opttemp optid (Vptr blk Ptrofs.zero) tle) m', ?_⟩
                  apply Clight.step_builtin
                  · exact EVAL_ARGS
                  · simpa only [external_call, Clight.semantics2] using EXT
                · intro st_tgt' STEP
                  cases STEP
                  · rename_i vargs_tgt vres_tgt m_tgt
                      EVAL_ARGS_TGT EXTCALL
                    have HVARGS : vargs_tgt = vargs :=
                      Clight_eval_exprlist_determ args vargs_tgt vargs
                        (Clight.globalenv prog) te tle m tyargs
                        EVAL_ARGS_TGT EVAL_ARGS
                    subst vargs_tgt
                    simp only [external_call] at EXTCALL
                    cases EXT
                    rename_i sz_src m_alloc_src ALLOC_SRC STORE_SRC
                    generalize HARGS : [Vptrofs sz_src] = vargs at EXTCALL
                    cases EXTCALL
                    rename_i sz_tgt m_alloc_tgt blk_tgt
                      ALLOC_TGT STORE_TGT
                    have HVAL :
                        Vptrofs sz_src = Vptrofs sz_tgt :=
                      (List.cons.inj HARGS).1
                    have HSZ : sz_tgt = sz_src := by
                      unfold Vptrofs at HVAL
                      cases hptr : Archi.ptr64 with
                      | false =>
                          simp only [hptr, Bool.false_eq_true, ite_false]
                            at HVAL
                          injection HVAL with HINT
                          rw [← Ptrofs.of_int_to_int sz_tgt hptr,
                            ← Ptrofs.of_int_to_int sz_src hptr]
                          rw [HINT]
                      | true =>
                          simp only [hptr, ite_true] at HVAL
                          injection HVAL with HINT
                          rw [← Ptrofs.of_int64_to_int64 sz_tgt hptr,
                            ← Ptrofs.of_int64_to_int64 sz_src hptr]
                          rw [HINT]
                    subst sz_tgt
                    have HALLOC :
                        (m_alloc_tgt, blk_tgt) = (m_alloc_src, blk) :=
                      ALLOC_TGT.symm.trans ALLOC_SRC
                    have HMALLOC : m_alloc_tgt = m_alloc_src :=
                      (Prod.mk.inj HALLOC).1
                    have HBLK_TGT : blk_tgt = blk :=
                      (Prod.mk.inj HALLOC).2
                    subst m_alloc_tgt
                    subst blk_tgt
                    have HMFINAL : m_tgt = m' :=
                      Option.some.inj (STORE_TGT.symm.trans STORE_SRC)
                    subst m_tgt
                    apply _sim._sim_intro
                    apply sim_def.sim_progress
                    right
                    apply CIH
                    refine ⟨rfl, rfl, ?_⟩
                    apply match_states.match_states_intro res tf
                      (Iris.Std.insert pstate MemI.v_mem
                        (some ((m' : mem)↑ : Any.t)))
                      e te
                      (set_opttemp_alist optid
                        (Vptr blk Ptrofs.zero) le)
                      (set_opttemp optid (Vptr blk Ptrofs.zero) tle)
                      Sskip m' tcont th tcont_head opttail ktr
                    · exact MGE
                    · exact MCE
                    · exact ME
                    · apply match_update_le
                      exact ML
                    · apply Iris.Std.LawfulPartialMap.all_insert
                      · exact ⟨_, rfl⟩
                      · exact WF
                    · exact Iris.Std.lookup_insert
                    · exact WFMS
                    · exact WFPUBLIC
                    · exact DCONT
                    · exact MCONT
                    · unfold compile_funbody interp_runtime_env
                      rw [itreeS.bind_bind]
                      assumption
                  · rename_i s1 s2 k' SKIP_OR_CONTINUE
                    rcases SKIP_OR_CONTINUE with H | H <;> cases H
                  · rename_i k' SKIP_OR_BREAK
                    rcases SKIP_OR_BREAK with H | H <;> cases H
          | EF_free =>
              rcases HASFUN with
                ⟨SALLOC, SFREE, LOAD, STORE, MEMCPY, SUBPTR, CMPPTR,
                  NONNULL, MALLOC, FREE, CAPTURE, GETPTR⟩
              apply step_free
                (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                (res := res) (L := Clight.semantics2 prog) (r := rr)
                (ms := ms) (tge := (Clight.globalenv prog).genv_genv)
                (m := m) (pstate := pstate) (thl := th) (WF := WF)
                (PSTATE := PSTATE) (FFIND := FREE) (vl := vargs)
              · exact H
              · intro vres m' th' EXT THMATCH'
                normalize
                unfold compile_funbody at THMATCH'
                rw [SimLEM.pull_tau] at THMATCH'
                get_tau
                apply paco4_fold
                apply _sim._sim_intro
                apply sim_def.sim_noevent_tgt
                · intro tr st_tgt' STEP
                  cases STEP
                  · rename_i vargs_tgt vres_tgt m_tgt
                      EVAL_ARGS_TGT EXTCALL
                    simp only [external_call] at EXTCALL
                    cases EXTCALL <;> rfl
                  · rename_i s1 s2 k' SKIP_OR_CONTINUE
                    rcases SKIP_OR_CONTINUE with H | H <;> cases H
                  · rename_i k' SKIP_OR_BREAK
                    rcases SKIP_OR_BREAK with H | H <;> cases H
                · refine ⟨E0,
                    State tf Sskip tcont te
                      (set_opttemp optid vres tle) m', ?_⟩
                  apply Clight.step_builtin
                  · exact EVAL_ARGS
                  · simpa only [external_call, Clight.semantics2] using EXT
                · intro st_tgt' STEP
                  cases STEP
                  · rename_i vargs_tgt vres_tgt m_tgt
                      EVAL_ARGS_TGT EXTCALL
                    have HVARGS : vargs_tgt = vargs :=
                      Clight_eval_exprlist_determ args vargs_tgt vargs
                        (Clight.globalenv prog) te tle m tyargs
                        EVAL_ARGS_TGT EVAL_ARGS
                    subst vargs_tgt
                    simp only [external_call] at EXTCALL
                    cases EXT
                    · rename_i lo_src sz_src addr_src POSITIVE_SRC
                        THMATCH_SRC TOPTR_SRC LOAD_SRC FREE_SRC
                      generalize HARGS : [addr_src] = vargs at EXTCALL
                      cases EXTCALL
                      · rename_i b_tgt lo_tgt sz_tgt addr_tgt
                          POSITIVE_TGT TOPTR_TGT LOAD_TGT FREE_TGT
                        have HADDR : addr_src = addr_tgt :=
                          (List.cons.inj HARGS).1
                        subst addr_tgt
                        have HPTR := Option.some.inj
                          (TOPTR_TGT.symm.trans TOPTR_SRC)
                        injection HPTR with HBLK_TGT HOFS_TGT
                        subst b_tgt
                        subst lo_tgt
                        have HVAL : Vptrofs sz_src = Vptrofs sz_tgt :=
                          Option.some.inj
                            (LOAD_SRC.symm.trans LOAD_TGT)
                        have HSZ : sz_tgt = sz_src := by
                          unfold Vptrofs at HVAL
                          cases hptr : Archi.ptr64 with
                          | false =>
                              simp only [hptr, Bool.false_eq_true,
                                ite_false] at HVAL
                              injection HVAL with HINT
                              rw [← Ptrofs.of_int_to_int sz_tgt hptr,
                                ← Ptrofs.of_int_to_int sz_src hptr]
                              rw [HINT]
                          | true =>
                              simp only [hptr, ite_true] at HVAL
                              injection HVAL with HINT
                              rw [← Ptrofs.of_int64_to_int64 sz_tgt hptr,
                                ← Ptrofs.of_int64_to_int64 sz_src hptr]
                              rw [HINT]
                        subst sz_tgt
                        have HMFINAL : m_tgt = m' :=
                          Option.some.inj
                            (FREE_TGT.symm.trans FREE_SRC)
                        subst m_tgt
                        apply _sim._sim_intro
                        apply sim_def.sim_progress
                        right
                        apply CIH
                        refine ⟨rfl, rfl, ?_⟩
                        apply match_states.match_states_intro res tf
                          (Iris.Std.insert pstate MemI.v_mem
                            (some ((m' : mem)↑ : Any.t)))
                          e te (set_opttemp_alist optid Vundef le)
                          (set_opttemp optid Vundef tle)
                          Sskip m' tcont th tcont_head opttail ktr
                        · exact MGE
                        · exact MCE
                        · exact ME
                        · apply match_update_le
                          exact ML
                        · apply Iris.Std.LawfulPartialMap.all_insert
                          · exact ⟨_, rfl⟩
                          · exact WF
                        · exact Iris.Std.lookup_insert
                        · exact WFMS
                        · exact WFPUBLIC
                        · exact DCONT
                        · exact MCONT
                        · unfold compile_funbody interp_runtime_env
                          rw [itreeS.bind_bind]
                          assumption
                      · have HADDR : addr_src = Vnullptr :=
                          (List.cons.inj HARGS).1
                        subst addr_src
                        cases hptr : Archi.ptr64 with
                        | false =>
                            have HEQ :
                                Int.eq Int.zero Int.zero = true := by
                              simp [Int.eq, wordEq]
                            simp only [Mem.to_ptr, Vnullptr, hptr,
                              Bool.false_eq_true, ite_false,
                              Bool.not_false, ite_true, HEQ] at TOPTR_SRC
                            cases TOPTR_SRC
                        | true =>
                            simp only [Mem.to_ptr, Vnullptr, hptr,
                              ite_true, Int64.eq_true] at TOPTR_SRC
                            cases TOPTR_SRC
                    · generalize HARGS : [Vnullptr] = vargs at EXTCALL
                      cases EXTCALL
                      · rename_i b_tgt lo_tgt sz_tgt addr_tgt
                          POSITIVE_TGT TOPTR_TGT LOAD_TGT FREE_TGT
                        have HADDR : Vnullptr = addr_tgt :=
                          (List.cons.inj HARGS).1
                        subst addr_tgt
                        cases hptr : Archi.ptr64 with
                        | false =>
                            have HEQ :
                                Int.eq Int.zero Int.zero = true := by
                              simp [Int.eq, wordEq]
                            simp only [Mem.to_ptr, Vnullptr, hptr,
                              Bool.false_eq_true, ite_false,
                              Bool.not_false, ite_true, HEQ] at TOPTR_TGT
                            cases TOPTR_TGT
                        | true =>
                            simp only [Mem.to_ptr, Vnullptr, hptr,
                              ite_true, Int64.eq_true] at TOPTR_TGT
                            cases TOPTR_TGT
                      · apply _sim._sim_intro
                        apply sim_def.sim_progress
                        right
                        apply CIH
                        refine ⟨rfl, rfl, ?_⟩
                        apply match_states.match_states_intro res tf
                          (Iris.Std.insert pstate MemI.v_mem
                            (some ((m : mem)↑ : Any.t)))
                          e te (set_opttemp_alist optid Vundef le)
                          (set_opttemp optid Vundef tle)
                          Sskip m tcont th tcont_head opttail ktr
                        · exact MGE
                        · exact MCE
                        · exact ME
                        · apply match_update_le
                          exact ML
                        · apply Iris.Std.LawfulPartialMap.all_insert
                          · exact ⟨_, rfl⟩
                          · exact WF
                        · exact Iris.Std.lookup_insert
                        · exact WFMS
                        · exact WFPUBLIC
                        · exact DCONT
                        · exact MCONT
                        · unfold compile_funbody interp_runtime_env
                          rw [itreeS.bind_bind]
                          assumption
                  · rename_i s1 s2 k' SKIP_OR_CONTINUE
                    rcases SKIP_OR_CONTINUE with H | H <;> cases H
                  · rename_i k' SKIP_OR_BREAK
                    rcases SKIP_OR_BREAK with H | H <;> cases H
          | EF_memcpy sz al =>
              rcases HASFUN with
                ⟨SALLOC, SFREE, LOAD, STORE, MEMCPY, SUBPTR, CMPPTR,
                  NONNULL, MALLOC, FREE, CAPTURE, GETPTR⟩
              apply step_memcpy
                (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                (res := res) (L := Clight.semantics2 prog) (r := rr)
                (ms := ms)
                (tge := Genv.to_senv
                  (Clight.globalenv prog).genv_genv)
                (m := m) (pstate := pstate) (thl := th) (WF := WF)
                (PSTATE := PSTATE) (FFIND := MEMCPY)
                (al := al) (sz := sz) (vl := vargs)
              · exact H
              · intro m' th' EXT THMATCH'
                normalize
                unfold compile_funbody at THMATCH'
                rw [SimLEM.pull_tau] at THMATCH'
                get_tau
                apply paco4_fold
                apply _sim._sim_intro
                apply sim_def.sim_noevent_tgt
                · intro tr st_tgt' STEP
                  cases STEP
                  · rename_i vargs_tgt vres_tgt m_tgt
                      EVAL_ARGS_TGT EXTCALL
                    simp only [external_call] at EXTCALL
                    cases EXTCALL <;> rfl
                  · rename_i s1 s2 k' SKIP_OR_CONTINUE
                    rcases SKIP_OR_CONTINUE with H | H <;> cases H
                  · rename_i k' SKIP_OR_BREAK
                    rcases SKIP_OR_BREAK with H | H <;> cases H
                · refine ⟨E0,
                    State tf Sskip tcont te
                      (set_opttemp optid Vundef tle) m', ?_⟩
                  apply Clight.step_builtin
                  · exact EVAL_ARGS
                  · simpa only [external_call, Clight.semantics2] using EXT
                · intro st_tgt' STEP
                  cases STEP
                  · rename_i vargs_tgt vres_tgt m_tgt
                      EVAL_ARGS_TGT EXTCALL
                    have HVARGS : vargs_tgt = vargs :=
                      Clight_eval_exprlist_determ args vargs_tgt vargs
                        (Clight.globalenv prog) te tle m tyargs
                        EVAL_ARGS_TGT EVAL_ARGS
                    subst vargs_tgt
                    simp only [external_call] at EXTCALL
                    cases EXT
                    · rename_i bdst_src odst_src bsrc_src osrc_src
                        bytes_src addr_src addr'_src SZ_SRC ALIGN_SRC
                        NONNEG_SRC SIZE_ALIGNED_SRC SRC_ALIGNED_SRC
                        DST_ALIGNED_SRC DISJOINT_SRC TOPTR1_SRC TOPTR2_SRC
                        LOAD_SRC STORE_SRC
                      cases EXTCALL
                      · rename_i bdst_tgt odst_tgt bsrc_tgt osrc_tgt
                          bytes_tgt SZ_TGT ALIGN_TGT NONNEG_TGT
                          SIZE_ALIGNED_TGT SRC_ALIGNED_TGT DST_ALIGNED_TGT
                          DISJOINT_TGT LOAD_TGT TOPTR1_TGT TOPTR2_TGT
                          STORE_TGT
                        have HDSTPTR :
                            Vptr bdst_tgt odst_tgt =
                              Vptr bdst_src odst_src :=
                          Option.some.inj
                            (TOPTR1_TGT.symm.trans TOPTR1_SRC)
                        injection HDSTPTR with HBDST HODST
                        subst bdst_tgt
                        subst odst_tgt
                        have HSRCPTR :
                            Vptr bsrc_tgt osrc_tgt =
                              Vptr bsrc_src osrc_src :=
                          Option.some.inj
                            (TOPTR2_TGT.symm.trans TOPTR2_SRC)
                        injection HSRCPTR with HBSRC HOSRC
                        subst bsrc_tgt
                        subst osrc_tgt
                        have HBYTES : bytes_tgt = bytes_src :=
                          Option.some.inj
                            (LOAD_TGT.symm.trans LOAD_SRC)
                        subst bytes_tgt
                        have HMFINAL : m_tgt = m' :=
                          Option.some.inj
                            (STORE_TGT.symm.trans STORE_SRC)
                        subst m_tgt
                        apply _sim._sim_intro
                        apply sim_def.sim_progress
                        right
                        apply CIH
                        refine ⟨rfl, rfl, ?_⟩
                        apply match_states.match_states_intro res tf
                          (Iris.Std.insert pstate MemI.v_mem
                            (some ((m' : mem)↑ : Any.t)))
                          e te (set_opttemp_alist optid Vundef le)
                          (set_opttemp optid Vundef tle)
                          Sskip m' tcont th tcont_head opttail ktr
                        · exact MGE
                        · exact MCE
                        · exact ME
                        · apply match_update_le
                          exact ML
                        · apply Iris.Std.LawfulPartialMap.all_insert
                          · exact ⟨_, rfl⟩
                          · exact WF
                        · exact Iris.Std.lookup_insert
                        · exact WFMS
                        · exact WFPUBLIC
                        · exact DCONT
                        · exact MCONT
                        · unfold compile_funbody interp_runtime_env
                          rw [itreeS.bind_bind]
                          assumption
                      · rename_i SZ_TGT
                        subst sz
                        exact (lt_irrefl (0 : ℤ) SZ_SRC).elim
                    · rename_i addr_src addr'_src SZ_SRC
                      cases EXTCALL
                      · rename_i bdst_tgt odst_tgt bsrc_tgt osrc_tgt
                          bytes_tgt SZ_TGT ALIGN_TGT NONNEG_TGT
                          SIZE_ALIGNED_TGT SRC_ALIGNED_TGT DST_ALIGNED_TGT
                          DISJOINT_TGT LOAD_TGT TOPTR1_TGT TOPTR2_TGT
                          STORE_TGT
                        subst sz
                        exact (lt_irrefl (0 : ℤ) SZ_TGT).elim
                      · apply _sim._sim_intro
                        apply sim_def.sim_progress
                        right
                        apply CIH
                        refine ⟨rfl, rfl, ?_⟩
                        apply match_states.match_states_intro res tf
                          (Iris.Std.insert pstate MemI.v_mem
                            (some ((m : mem)↑ : Any.t)))
                          e te (set_opttemp_alist optid Vundef le)
                          (set_opttemp optid Vundef tle)
                          Sskip m tcont th tcont_head opttail ktr
                        · exact MGE
                        · exact MCE
                        · exact ME
                        · apply match_update_le
                          exact ML
                        · apply Iris.Std.LawfulPartialMap.all_insert
                          · exact ⟨_, rfl⟩
                          · exact WF
                        · exact Iris.Std.lookup_insert
                        · exact WFMS
                        · exact WFPUBLIC
                        · exact DCONT
                        · exact MCONT
                        · unfold compile_funbody interp_runtime_env
                          rw [itreeS.bind_bind]
                          assumption
                  · rename_i s1 s2 k' SKIP_OR_CONTINUE
                    rcases SKIP_OR_CONTINUE with H | H <;> cases H
                  · rename_i k' SKIP_OR_BREAK
                    rcases SKIP_OR_BREAK with H | H <;> cases H
          | EF_annot kind txt annot_tys =>
              apply step_annot
                (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                (prog := prog) (r := rr) (ms := ms) (m := m)
                (pstate := pstate) (thl := th) (k := tcont)
                (WF := WF) (PSTATE := PSTATE) (sgenv := sk)
                (publics := publics) (tf := tf) (te := te) (tle := tle)
                (oid := optid) (vl := vargs) (kind := kind) (txt := txt)
                (tys := annot_tys)
              · exact MGE
              · exact WFPUBLIC
              · exact ⟨tyargs, Or.inr ⟨args, rfl, EVAL_ARGS⟩⟩
              · exact H
              · intro retv th' THMATCH'
                normalize
                unfold compile_funbody at THMATCH'
                rw [SimLEM.pull_tau] at THMATCH'
                get_tau
                apply paco4_fold
                apply _sim._sim_intro
                apply sim_def.sim_progress
                right
                apply CIH
                refine ⟨rfl, rfl, ?_⟩
                apply match_states.match_states_intro res tf pstate e te
                  (set_opttemp_alist optid retv le)
                  (set_opttemp optid retv tle)
                  Sskip m tcont th tcont_head opttail ktr
                · exact MGE
                · exact MCE
                · exact ME
                · apply match_update_le
                  exact ML
                · exact WF
                · exact PSTATE
                · exact WFMS
                · exact WFPUBLIC
                · exact DCONT
                · exact MCONT
                · unfold compile_funbody interp_runtime_env
                  rw [itreeS.bind_bind]
                  assumption
          | EF_annot_val kind txt annot_ty =>
              apply step_annot_val
                (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                (prog := prog) (r := rr) (ms := ms) (m := m)
                (pstate := pstate) (thl := th) (k := tcont)
                (WF := WF) (PSTATE := PSTATE) (sgenv := sk)
                (publics := publics) (tf := tf) (te := te) (tle := tle)
                (oid := optid) (vl := vargs) (kind := kind) (txt := txt)
                (ty := annot_ty)
              · exact MGE
              · exact WFPUBLIC
              · exact ⟨tyargs, Or.inr ⟨args, rfl, EVAL_ARGS⟩⟩
              · exact H
              · intro retv th' THMATCH'
                normalize
                unfold compile_funbody at THMATCH'
                rw [SimLEM.pull_tau] at THMATCH'
                get_tau
                apply paco4_fold
                apply _sim._sim_intro
                apply sim_def.sim_progress
                right
                apply CIH
                refine ⟨rfl, rfl, ?_⟩
                apply match_states.match_states_intro res tf pstate e te
                  (set_opttemp_alist optid retv le)
                  (set_opttemp optid retv tle)
                  Sskip m tcont th tcont_head opttail ktr
                · exact MGE
                · exact MCE
                · exact ME
                · apply match_update_le
                  exact ML
                · exact WF
                · exact PSTATE
                · exact WFMS
                · exact WFPUBLIC
                · exact DCONT
                · exact MCONT
                · unfold compile_funbody interp_runtime_env
                  rw [itreeS.bind_bind]
                  assumption
          | EF_inline_asm txt sg clobbers =>
              apply step_inline_asm
                (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                (prog := prog) (r := rr) (ms := ms) (m := m)
                (pstate := pstate) (thl := th) (k := tcont)
                (WF := WF) (PSTATE := PSTATE) (tf := tf) (te := te)
                (tle := tle) (oid := optid) (txt := txt) (sig := sg)
                (clb := clobbers) (vl := vargs)
              · exact ⟨tyargs, Or.inr ⟨args, rfl, EVAL_ARGS⟩⟩
              · exact INLINE_AXIOM
              · exact H
              · intro m' retv th' THMATCH'
                normalize
                unfold compile_funbody at THMATCH'
                rw [SimLEM.pull_tau] at THMATCH'
                get_tau
                apply paco4_fold
                apply _sim._sim_intro
                apply sim_def.sim_progress
                right
                apply CIH
                refine ⟨rfl, rfl, ?_⟩
                apply match_states.match_states_intro res tf
                  (Iris.Std.insert pstate MemI.v_mem
                    (some ((m' : mem)↑ : Any.t)))
                  e te (set_opttemp_alist optid retv le)
                  (set_opttemp optid retv tle)
                  Sskip m' tcont th tcont_head opttail ktr
                · exact MGE
                · exact MCE
                · exact ME
                · apply match_update_le
                  exact ML
                · apply Iris.Std.LawfulPartialMap.all_insert
                  · exact ⟨_, rfl⟩
                  · exact WF
                · exact Iris.Std.lookup_insert
                · exact WFMS
                · exact WFPUBLIC
                · exact DCONT
                · exact MCONT
                · unfold compile_funbody interp_runtime_env
                  rw [itreeS.bind_bind]
                  assumption
          | EF_debug kind text debug_tys =>
              simp only [_extcall_c] at H
              normalize
              unfold compile_funbody at H
              rw [SimLEM.pull_tau] at H
              get_tau
              apply paco4_fold
              apply _sim._sim_intro
              apply sim_def.sim_noevent_tgt
              · intro tr st_tgt' STEP
                cases STEP
                · rename_i vargs_tgt vres_tgt m_tgt
                    EVAL_ARGS_TGT EXTCALL
                  simp only [external_call] at EXTCALL
                  cases EXTCALL
                  rfl
                · rename_i s1 s2 k' SKIP_OR_CONTINUE
                  rcases SKIP_OR_CONTINUE with H | H <;> cases H
                · rename_i k' SKIP_OR_BREAK
                  rcases SKIP_OR_BREAK with H | H <;> cases H
              · refine ⟨E0,
                  State tf Sskip tcont te
                    (set_opttemp optid Vundef tle) m, ?_⟩
                apply Clight.step_builtin
                · exact EVAL_ARGS
                · simp only [external_call]
                  exact extcall_debug_sem_intro vargs m
              · intro st_tgt' STEP
                cases STEP
                · rename_i vargs_tgt vres_tgt m_tgt
                    EVAL_ARGS_TGT EXTCALL
                  have HVARGS : vargs_tgt = vargs :=
                    Clight_eval_exprlist_determ args vargs_tgt vargs
                      (Clight.globalenv prog) te tle m tyargs
                      EVAL_ARGS_TGT EVAL_ARGS
                  subst vargs_tgt
                  simp only [external_call] at EXTCALL
                  cases EXTCALL
                  apply _sim._sim_intro
                  apply sim_def.sim_progress
                  right
                  apply CIH
                  refine ⟨rfl, rfl, ?_⟩
                  apply match_states.match_states_intro res tf pstate e te
                    (set_opttemp_alist optid Vundef le)
                    (set_opttemp optid Vundef tle)
                    Sskip m tcont th tcont_head opttail ktr
                  · exact MGE
                  · exact MCE
                  · exact ME
                  · apply match_update_le
                    exact ML
                  · exact WF
                  · exact PSTATE
                  · exact WFMS
                  · exact WFPUBLIC
                  · exact DCONT
                  · exact MCONT
                  · unfold compile_funbody interp_runtime_env
                    rw [itreeS.bind_bind]
                    exact H
                · rename_i s1 s2 k' SKIP_OR_CONTINUE
                  rcases SKIP_OR_CONTINUE with H | H <;> cases H
                · rename_i k' SKIP_OR_BREAK
                  rcases SKIP_OR_BREAK with H | H <;> cases H
          | EF_capture =>
              rcases HASFUN with
                ⟨SALLOC, SFREE, LOAD, STORE, MEMCPY, SUBPTR, CMPPTR,
                  NONNULL, MALLOC, FREE, CAPTURE, GETPTR⟩
              apply step_capture
                (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
                (prog := prog) (r := rr) (ms := ms)
                (tge := Genv.to_senv
                  (Clight.globalenv prog).genv_genv)
                (m := m) (k := tcont) (pstate := pstate) (thl := th)
                (WF := WF) (PSTATE := PSTATE) (FFIND := CAPTURE)
                (vl := vargs) (oid := optid) (tf := tf) (te := te)
                (tle := tle)
              · exact ⟨tyargs, Or.inr ⟨args, rfl, EVAL_ARGS⟩⟩
              · exact H
              · intro m' vres th' THMATCH' EXT
                normalize
                unfold compile_funbody at THMATCH'
                rw [SimLEM.pull_tau] at THMATCH'
                get_tau
                apply paco4_fold
                apply _sim._sim_intro
                apply sim_def.sim_progress
                right
                apply CIH
                refine ⟨rfl, rfl, ?_⟩
                apply match_states.match_states_intro res tf
                  (Iris.Std.insert pstate MemI.v_mem
                    (some ((m' : mem)↑ : Any.t)))
                  e te (set_opttemp_alist optid vres le)
                  (set_opttemp optid vres tle)
                  Sskip m' tcont th tcont_head opttail ktr
                · exact MGE
                · exact MCE
                · exact ME
                · apply match_update_le
                  exact ML
                · apply Iris.Std.LawfulPartialMap.all_insert
                  · exact ⟨_, rfl⟩
                  · exact WF
                · exact Iris.Std.lookup_insert
                · exact WFMS
                · exact WFPUBLIC
                · exact DCONT
                · exact MCONT
                · unfold compile_funbody interp_runtime_env
                  rw [itreeS.bind_bind]
                  assumption
      | Ssequence s1 s2 =>
          rw [itreeS.unfold_iter] at THMATCH
          simp only [handle_runtime_env] at THMATCH
          normalize
          rw [SimLEM.pull_tau] at THMATCH
          get_tau
          apply paco4_fold
          apply _sim._sim_intro
          apply sim_def.sim_noevent_tgt
          · intro tr st_tgt' STEP
            cases STEP <;> rfl
          · exact ⟨E0, State tf s1 (Kseq s2 tcont) te tle m,
              Clight.step_seq _ _ _ _ _ _ _⟩
          · intro st_tgt' STEP
            cases STEP
            · apply _sim._sim_intro
              apply sim_def.sim_progress
              right
              apply CIH
              refine ⟨rfl, rfl, ?_⟩
              apply match_states.match_states_intro res tf pstate e te le tle
                s1 m (Kseq s2 tcont) th (Kseq s2 tcont_head) opttail ktr
              · exact MGE
              · exact MCE
              · exact ME
              · exact ML
              · exact WF
              · exact PSTATE
              · exact WFMS
              · exact WFPUBLIC
              · simp only [split_cont]
                rw [DCONT]
              · exact MCONT
              · unfold compile_funbody interp_runtime_env
                rw [itreeS.bind_bind]
                exact H
            · rename_i SKIP_OR_CONTINUE
              rcases SKIP_OR_CONTINUE with H | H <;> cases H
            · rename_i SKIP_OR_BREAK
              rcases SKIP_OR_BREAK with H | H <;> cases H
      | Sifthenelse a s1 s2 =>
          rw [itreeS.unfold_iter] at THMATCH
          simp only [handle_runtime_env] at THMATCH
          normalize
          use_lemma (step_eval_expr (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) res)
          rename_i b_eval v EVAL
          normalize
          rcases HASFUN with
            ⟨SALLOC, SFREE, LOAD, STORE, MEMCPY, SUBPTR, CMPPTR,
              NONNULL, MALLOC, FREE, CAPTURE, GETPTR⟩
          use_lemma (step_bool_val (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) res)
          rename_i b_bool b0 BOOL
          normalize
          unfold compile_funbody at H
          rw [SimLEM.pull_tau] at H
          get_tau
          apply paco4_fold
          apply _sim._sim_intro
          apply sim_def.sim_noevent_tgt
          · intro tr st_tgt' STEP
            cases STEP <;> rfl
          · exact ⟨E0, State tf (if b0 then s1 else s2) tcont te tle m,
              Clight.step_ifthenelse tf a s1 s2 tcont te tle m v b0
                EVAL BOOL⟩
          · intro st_tgt' STEP
            cases STEP
            · rename_i v1 b1 BOOL_TGT EVAL_TGT
              have HV : v1 = v :=
                Clight_eval_expr_determ a (Clight.globalenv prog) te tle m
                  v1 v EVAL_TGT EVAL
              subst v1
              have HB : b1 = b0 :=
                Option.some.inj (BOOL_TGT.symm.trans BOOL)
              subst b1
              apply _sim._sim_intro
              apply sim_def.sim_progress
              right
              apply CIH
              refine ⟨rfl, rfl, ?_⟩
              apply match_states.match_states_intro res tf pstate e te le tle
                (if b0 then s1 else s2) m tcont th tcont_head opttail ktr
              · exact MGE
              · exact MCE
              · exact ME
              · exact ML
              · exact WF
              · exact PSTATE
              · exact WFMS
              · exact WFPUBLIC
              · exact DCONT
              · exact MCONT
              · unfold compile_funbody interp_runtime_env
                rw [itreeS.bind_bind]
                exact H
            · rename_i SKIP_OR_CONTINUE
              rcases SKIP_OR_CONTINUE with HCONTRA | HCONTRA <;>
                cases HCONTRA
            · rename_i SKIP_OR_BREAK
              rcases SKIP_OR_BREAK with HCONTRA | HCONTRA <;>
                cases HCONTRA
      | Sloop s1 s2 =>
          rw [itreeS.unfold_iter] at THMATCH
          simp only [handle_runtime_env] at THMATCH
          normalize
          rw [SimLEM.pull_tau] at THMATCH
          get_tau
          apply paco4_fold
          apply _sim._sim_intro
          apply sim_def.sim_noevent_tgt
          · intro tr st_tgt' STEP
            cases STEP <;> rfl
          · exact ⟨E0, State tf s1 (Kloop1 s1 s2 tcont) te tle m,
              Clight.step_loop _ _ _ _ _ _ _⟩
          · intro st_tgt' STEP
            cases STEP
            · apply _sim._sim_intro
              apply sim_def.sim_progress
              right
              apply CIH
              refine ⟨rfl, rfl, ?_⟩
              apply match_states.match_states_intro res tf pstate e te le tle
                s1 m (Kloop1 s1 s2 tcont) th
                (Kloop1 s1 s2 tcont_head) opttail ktr
              · exact MGE
              · exact MCE
              · exact ME
              · exact ML
              · exact WF
              · exact PSTATE
              · exact WFMS
              · exact WFPUBLIC
              · simp only [split_cont]
                rw [DCONT]
              · exact MCONT
              · unfold compile_funbody interp_runtime_env
                rw [itreeS.bind_bind]
                exact H
            · rename_i SKIP_OR_CONTINUE
              rcases SKIP_OR_CONTINUE with HCONTRA | HCONTRA <;>
                cases HCONTRA
            · rename_i SKIP_OR_BREAK
              rcases SKIP_OR_BREAK with HCONTRA | HCONTRA <;>
                cases HCONTRA
      | Sbreak =>
          rw [itreeS.unfold_iter] at THMATCH
          cases tcont with
          | Kstop =>
              simp only [split_cont] at DCONT
              cases DCONT
              simp only [handle_runtime_env] at THMATCH
              normalize
              removeUB
          | Kseq s k =>
              cases HS : split_cont k with
              | mk head tail =>
                  simp only [split_cont] at DCONT
                  rw [HS] at DCONT
                  dsimp only at DCONT
                  cases DCONT
                  simp only [handle_runtime_env] at THMATCH
                  normalize
                  rw [SimLEM.pull_tau] at THMATCH
                  get_tau
                  apply paco4_fold
                  apply _sim._sim_intro
                  apply sim_def.sim_noevent_tgt
                  · intro tr st_tgt' STEP
                    cases STEP <;> rfl
                  · exact ⟨E0, State tf Sbreak k te tle m,
                      Clight.step_break_seq tf s k te tle m⟩
                  · intro st_tgt' STEP
                    cases STEP
                    apply _sim._sim_intro
                    apply sim_def.sim_progress
                    right
                    apply CIH
                    refine ⟨rfl, rfl, ?_⟩
                    apply match_states.match_states_intro res tf pstate e te
                      le tle Sbreak m k th head opttail ktr
                    · exact MGE
                    · exact MCE
                    · exact ME
                    · exact ML
                    · exact WF
                    · exact PSTATE
                    · exact WFMS
                    · exact WFPUBLIC
                    · exact HS
                    · exact MCONT
                    · unfold compile_funbody interp_runtime_env
                      rw [itreeS.bind_bind]
                      exact H
          | Kloop1 s1 s2 k =>
              cases HS : split_cont k with
              | mk head tail =>
                  simp only [split_cont] at DCONT
                  rw [HS] at DCONT
                  dsimp only at DCONT
                  cases DCONT
                  simp only [handle_runtime_env] at THMATCH
                  normalize
                  rw [SimLEM.pull_tau] at THMATCH
                  get_tau
                  apply paco4_fold
                  apply _sim._sim_intro
                  apply sim_def.sim_noevent_tgt
                  · intro tr st_tgt' STEP
                    cases STEP <;> rfl
                  · exact ⟨E0, State tf Sskip k te tle m,
                      Clight.step_break_loop1 tf s1 s2 k te tle m⟩
                  · intro st_tgt' STEP
                    cases STEP
                    · rename_i SKIP_OR_CONTINUE
                      rcases SKIP_OR_CONTINUE with HCONTRA | HCONTRA <;>
                        cases HCONTRA
                    · apply _sim._sim_intro
                      apply sim_def.sim_progress
                      right
                      apply CIH
                      refine ⟨rfl, rfl, ?_⟩
                      apply match_states.match_states_intro res tf pstate e te
                        le tle Sskip m k th head opttail ktr
                      · exact MGE
                      · exact MCE
                      · exact ME
                      · exact ML
                      · exact WF
                      · exact PSTATE
                      · exact WFMS
                      · exact WFPUBLIC
                      · exact HS
                      · exact MCONT
                      · unfold compile_funbody interp_runtime_env
                        rw [itreeS.bind_bind]
                        exact H
          | Kloop2 s1 s2 k =>
              cases HS : split_cont k with
              | mk head tail =>
                  simp only [split_cont] at DCONT
                  rw [HS] at DCONT
                  dsimp only at DCONT
                  cases DCONT
                  simp only [handle_runtime_env] at THMATCH
                  normalize
                  rw [SimLEM.pull_tau] at THMATCH
                  get_tau
                  apply paco4_fold
                  apply _sim._sim_intro
                  apply sim_def.sim_noevent_tgt
                  · intro tr st_tgt' STEP
                    cases STEP <;> rfl
                  · exact ⟨E0, State tf Sskip k te tle m,
                      Clight.step_break_loop2 tf s1 s2 k te tle m⟩
                  · intro st_tgt' STEP
                    cases STEP
                    apply _sim._sim_intro
                    apply sim_def.sim_progress
                    right
                    apply CIH
                    refine ⟨rfl, rfl, ?_⟩
                    apply match_states.match_states_intro res tf pstate e te
                      le tle Sskip m k th head opttail ktr
                    · exact MGE
                    · exact MCE
                    · exact ME
                    · exact ML
                    · exact WF
                    · exact PSTATE
                    · exact WFMS
                    · exact WFPUBLIC
                    · exact HS
                    · exact MCONT
                    · unfold compile_funbody interp_runtime_env
                      rw [itreeS.bind_bind]
                      exact H
          | Kswitch k =>
              cases HS : split_cont k with
              | mk head tail =>
                  simp only [split_cont] at DCONT
                  rw [HS] at DCONT
                  dsimp only at DCONT
                  cases DCONT
                  simp only [handle_runtime_env] at THMATCH
                  normalize
                  rw [SimLEM.pull_tau] at THMATCH
                  get_tau
                  apply paco4_fold
                  apply _sim._sim_intro
                  apply sim_def.sim_noevent_tgt
                  · intro tr st_tgt' STEP
                    cases STEP <;> rfl
                  · exact ⟨E0, State tf Sskip k te tle m,
                      Clight.step_skip_break_switch tf Sbreak k te tle m
                        (Or.inr rfl)⟩
                  · intro st_tgt' STEP
                    cases STEP
                    apply _sim._sim_intro
                    apply sim_def.sim_progress
                    right
                    apply CIH
                    refine ⟨rfl, rfl, ?_⟩
                    apply match_states.match_states_intro res tf pstate e te
                      le tle Sskip m k th head opttail ktr
                    · exact MGE
                    · exact MCE
                    · exact ME
                    · exact ML
                    · exact WF
                    · exact PSTATE
                    · exact WFMS
                    · exact WFPUBLIC
                    · exact HS
                    · exact MCONT
                    · unfold compile_funbody interp_runtime_env
                      rw [itreeS.bind_bind]
                      exact H
          | Kcall oid f te0 tle0 k =>
              simp only [split_cont] at DCONT
              cases DCONT
              simp only [handle_runtime_env] at THMATCH
              normalize
              removeUB
      | Scontinue =>
          rw [itreeS.unfold_iter] at THMATCH
          cases tcont with
          | Kstop =>
              simp only [split_cont] at DCONT
              cases DCONT
              simp only [handle_runtime_env] at THMATCH
              normalize
              removeUB
          | Kseq s k =>
              cases HS : split_cont k with
              | mk head tail =>
                  simp only [split_cont] at DCONT
                  rw [HS] at DCONT
                  dsimp only at DCONT
                  cases DCONT
                  simp only [handle_runtime_env] at THMATCH
                  normalize
                  rw [SimLEM.pull_tau] at THMATCH
                  get_tau
                  apply paco4_fold
                  apply _sim._sim_intro
                  apply sim_def.sim_noevent_tgt
                  · intro tr st_tgt' STEP
                    cases STEP <;> rfl
                  · exact ⟨E0, State tf Scontinue k te tle m,
                      Clight.step_continue_seq tf s k te tle m⟩
                  · intro st_tgt' STEP
                    cases STEP
                    apply _sim._sim_intro
                    apply sim_def.sim_progress
                    right
                    apply CIH
                    refine ⟨rfl, rfl, ?_⟩
                    apply match_states.match_states_intro res tf pstate e te
                      le tle Scontinue m k th head opttail ktr
                    · exact MGE
                    · exact MCE
                    · exact ME
                    · exact ML
                    · exact WF
                    · exact PSTATE
                    · exact WFMS
                    · exact WFPUBLIC
                    · exact HS
                    · exact MCONT
                    · unfold compile_funbody interp_runtime_env
                      rw [itreeS.bind_bind]
                      exact H
          | Kloop1 s1 s2 k =>
              cases HS : split_cont k with
              | mk head tail =>
                  simp only [split_cont] at DCONT
                  rw [HS] at DCONT
                  dsimp only at DCONT
                  cases DCONT
                  simp only [handle_runtime_env] at THMATCH
                  normalize
                  rw [SimLEM.pull_tau] at THMATCH
                  get_tau
                  apply paco4_fold
                  apply _sim._sim_intro
                  apply sim_def.sim_noevent_tgt
                  · intro tr st_tgt' STEP
                    cases STEP <;> rfl
                  · exact ⟨E0,
                      State tf s2 (Kloop2 s1 s2 k) te tle m,
                      Clight.step_skip_or_continue_loop1 tf s1 s2 k te tle m
                        Scontinue (Or.inr rfl)⟩
                  · intro st_tgt' STEP
                    cases STEP
                    apply _sim._sim_intro
                    apply sim_def.sim_progress
                    right
                    apply CIH
                    refine ⟨rfl, rfl, ?_⟩
                    apply match_states.match_states_intro res tf pstate e te
                      le tle s2 m (Kloop2 s1 s2 k) th
                      (Kloop2 s1 s2 head) opttail ktr
                    · exact MGE
                    · exact MCE
                    · exact ME
                    · exact ML
                    · exact WF
                    · exact PSTATE
                    · exact WFMS
                    · exact WFPUBLIC
                    · simp only [split_cont]
                      rw [HS]
                    · exact MCONT
                    · unfold compile_funbody interp_runtime_env
                      rw [itreeS.bind_bind]
                      exact H
          | Kloop2 s1 s2 k =>
              cases HS : split_cont k with
              | mk head tail =>
                  simp only [split_cont] at DCONT
                  rw [HS] at DCONT
                  dsimp only at DCONT
                  cases DCONT
                  simp only [handle_runtime_env] at THMATCH
                  normalize
                  removeUB
          | Kswitch k =>
              cases HS : split_cont k with
              | mk head tail =>
                  simp only [split_cont] at DCONT
                  rw [HS] at DCONT
                  dsimp only at DCONT
                  cases DCONT
                  simp only [handle_runtime_env] at THMATCH
                  normalize
                  rw [SimLEM.pull_tau] at THMATCH
                  get_tau
                  apply paco4_fold
                  apply _sim._sim_intro
                  apply sim_def.sim_noevent_tgt
                  · intro tr st_tgt' STEP
                    cases STEP <;> rfl
                  · exact ⟨E0, State tf Scontinue k te tle m,
                      Clight.step_continue_switch tf k te tle m⟩
                  · intro st_tgt' STEP
                    cases STEP with
                    | step_skip_break_switch _ _ _ _ _ _ SKIP_OR_BREAK =>
                        rcases SKIP_OR_BREAK with HCONTRA | HCONTRA <;>
                          cases HCONTRA
                    | step_continue_switch =>
                        apply _sim._sim_intro
                        apply sim_def.sim_progress
                        right
                        apply CIH
                        refine ⟨rfl, rfl, ?_⟩
                        apply match_states.match_states_intro res tf pstate e te
                          le tle Scontinue m k th head opttail ktr
                        · exact MGE
                        · exact MCE
                        · exact ME
                        · exact ML
                        · exact WF
                        · exact PSTATE
                        · exact WFMS
                        · exact WFPUBLIC
                        · exact HS
                        · exact MCONT
                        · unfold compile_funbody interp_runtime_env
                          rw [itreeS.bind_bind]
                          exact H
          | Kcall oid f te0 tle0 k =>
              simp only [split_cont] at DCONT
              cases DCONT
              simp only [handle_runtime_env] at THMATCH
              normalize
              removeUB
      | Sreturn result =>
          rw [itreeS.unfold_iter] at THMATCH
          simp only [handle_runtime_env.eq_def] at THMATCH
          have SPLIT_CALL :
              split_cont (call_cont tcont) =
                (call_cont tcont_head, opttail) := by
            clear MCONT
            induction tcont generalizing tcont_head opttail with
            | Kstop =>
                simp only [split_cont] at DCONT
                cases DCONT
                rfl
            | Kseq stmt tcont IH =>
                simp only [split_cont] at DCONT
                cases HS : split_cont tcont with
                | mk head tail =>
                    rw [HS] at DCONT
                    dsimp only at DCONT
                    cases DCONT
                    simpa only [call_cont] using IH head opttail HS
            | Kloop1 s1 s2 tcont IH =>
                simp only [split_cont] at DCONT
                cases HS : split_cont tcont with
                | mk head tail =>
                    rw [HS] at DCONT
                    dsimp only at DCONT
                    cases DCONT
                    simpa only [call_cont] using IH head opttail HS
            | Kloop2 s1 s2 tcont IH =>
                simp only [split_cont] at DCONT
                cases HS : split_cont tcont with
                | mk head tail =>
                    rw [HS] at DCONT
                    dsimp only at DCONT
                    cases DCONT
                    simpa only [call_cont] using IH head opttail HS
            | Kswitch tcont IH =>
                simp only [split_cont] at DCONT
                cases HS : split_cont tcont with
                | mk head tail =>
                    rw [HS] at DCONT
                    dsimp only at DCONT
                    cases DCONT
                    simpa only [call_cont] using IH head opttail HS
            | Kcall oid f e le tcont IH =>
                simp only [split_cont] at DCONT
                cases DCONT
                rfl
          cases result with
          | none =>
              normalize
              rcases HASFUN with
                ⟨SALLOC, SFREE, LOAD, STORE, MEMCPY, SUBPTR, CMPPTR,
                  NONNULL, MALLOC, FREE, CAPTURE, GETPTR⟩
              unfold interp_runtime_free at THMATCH
              rw [itreeS.bind_bind] at THMATCH
              use_lemma (step_freeing_stack (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) (τ := τ) res)
              rename_i b_after_free_return m' FREE_STACK
              normalize
              apply paco4_fold
              apply _sim._sim_intro
              apply sim_def.sim_noevent_tgt
              · intro tr st_tgt' STEP
                cases STEP <;> rfl
              · exact ⟨E0, Returnstate Vundef (call_cont tcont) m',
                  Clight.step_return_0 tf tcont te tle m m' FREE_STACK⟩
              · intro st_tgt' STEP
                cases STEP with
                | step_skip_or_continue_loop1 =>
                    rename_i s1 s2 k SKIP_OR_CONTINUE
                    rcases SKIP_OR_CONTINUE with HCONTRA | HCONTRA <;>
                      cases HCONTRA
                | step_return_0 _ _ _ _ _ m_tgt FREE_TGT =>
                    have HM : m_tgt = m' :=
                      Option.some.inj (FREE_TGT.symm.trans FREE_STACK)
                    subst m_tgt
                    have HC_VALID : is_call_cont (call_cont tcont) :=
                      call_cont_is_call_cont tcont
                    cases HC : call_cont tcont with
                    | Kstop =>
                        rw [HC] at SPLIT_CALL
                        simp only [split_cont, Prod.mk.injEq] at SPLIT_CALL
                        rcases SPLIT_CALL with ⟨HEAD_STOP, rfl⟩
                        unfold compile_funbody at H
                        normalize
                        get_ret
                        cases MCONT
                        normalize
                        normalize
                        apply paco4_unfold (_sim (Clight.semantics2 prog))
                          (sim_mon (Clight.semantics2 prog)) rr
                        get_tau
                        removeUB
                        rename_i xopt x HX
                        cases HX
                        unfold InitI.is_int at H
                        unfold compile_funbody at H
                        normalize
                        apply SimLEM.kill_by_ub (Γ := Γ) («Σ» := «Σ»)
                          (α := α) (β := β) (τ := τ)
                          (L := Clight.semantics2 prog) (X := Any.t)
                          (r := rr) (scopes := []) (thl := th)
                          (ktr := fun h => False.elim h)
                          (ktr' := fun x => Ret x)
                        simpa only [itreeS.bind_ret_r, triggerUB, unwrapU, impossibleU] using H
                    | Kseq s k =>
                        rw [HC] at HC_VALID
                        simp only [is_call_cont] at HC_VALID
                    | Kloop1 s1 s2 k =>
                        rw [HC] at HC_VALID
                        simp only [is_call_cont] at HC_VALID
                    | Kloop2 s1 s2 k =>
                        rw [HC] at HC_VALID
                        simp only [is_call_cont] at HC_VALID
                    | Kswitch k =>
                        rw [HC] at HC_VALID
                        simp only [is_call_cont] at HC_VALID
                    | Kcall oid f te0 tle0 k =>
                        rw [HC] at SPLIT_CALL
                        simp only [split_cont, Prod.mk.injEq] at SPLIT_CALL
                        rcases SPLIT_CALL with ⟨HEAD_STOP, rfl⟩
                        unfold compile_funbody at H
                        normalize
                        get_ret
                        cases MCONT
                        rename_i tcont' opt e' le' ktr' REC ITR ME' ML' MAIN
                        subst ktr
                        unfold compile_funbody at H
                        normalize
                        normalize
                        apply paco4_unfold (_sim (Clight.semantics2 prog))
                          (sim_mon (Clight.semantics2 prog)) rr
                        get_tau
                        removeUB
                        rename_i xopt vret HRET
                        cases HRET
                        normalize
                        rw [SimLEM.pull_tau] at H
                        get_tau
                        apply paco4_fold
                        apply _sim._sim_intro
                        apply sim_def.sim_noevent_tgt
                        · intro tr st_tgt' STEP
                          cases STEP <;> rfl
                        · exact ⟨E0,
                            State f Sskip k te0
                              (set_opttemp oid Vundef tle0) m',
                            Clight.step_returnstate Vundef oid f te0 tle0 k
                              m'⟩
                        · intro st_tgt' STEP
                          cases STEP
                          apply _sim._sim_intro
                          apply sim_def.sim_progress
                          right
                          apply CIH
                          refine ⟨rfl, rfl, ?_⟩
                          apply match_states.match_states_intro res f
                            (Iris.Std.insert pstate MemI.v_mem
                              (some ((m' : mem)↑ : Any.t)))
                            e' te0 (set_opttemp_alist oid Vundef le')
                            (set_opttemp oid Vundef tle0) Sskip m' k th
                            tcont' opt ktr'
                          · exact MGE
                          · exact MCE
                          · exact ME'
                          · apply match_update_le
                            exact ML'
                          · apply Iris.Std.LawfulPartialMap.all_insert
                            · exact ⟨_, rfl⟩
                            · exact WF
                          · exact Iris.Std.lookup_insert
                          · exact WFMS
                          · exact WFPUBLIC
                          · exact MAIN
                          · exact REC
                          · unfold compile_funbody
                            exact H
                | step_skip_break_switch _ _ _ _ _ _ SKIP_OR_BREAK =>
                    rcases SKIP_OR_BREAK with HCONTRA | HCONTRA <;>
                      cases HCONTRA
          | some a =>
              normalize
              use_lemma (step_eval_expr (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) res)
              rename_i b_eval_return v EVAL
              normalize
              rcases HASFUN with
                ⟨SALLOC, SFREE, LOAD, STORE, MEMCPY, SUBPTR, CMPPTR,
                  NONNULL, MALLOC, FREE, CAPTURE, GETPTR⟩
              use_lemma (step_sem_cast (Γ := Γ) («Σ» := «Σ») (α := α)
                (β := β) (τ := τ) res)
              rename_i b_cast_return v' CAST
              normalize
              unfold interp_runtime_free at H
              rw [itreeS.bind_bind] at H
              use_lemma (step_freeing_stack (Γ := Γ) («Σ» := «Σ»)
                (α := α) (β := β) (τ := τ) res)
              rename_i b_after_free_return m' FREE_STACK
              normalize
              unfold compile_funbody at H
              rw [SimLEM.get_ret] at H
              apply paco4_fold
              apply _sim._sim_intro
              apply sim_def.sim_noevent_tgt
              · intro tr st_tgt' STEP
                cases STEP <;> rfl
              · exact ⟨E0, Returnstate v' (call_cont tcont) m',
                  Clight.step_return_1 tf a tcont te tle m v v' m'
                    EVAL CAST FREE_STACK⟩
              · intro st_tgt' STEP
                cases STEP with
                | step_skip_or_continue_loop1 =>
                    rename_i s1 s2 k SKIP_OR_CONTINUE
                    rcases SKIP_OR_CONTINUE with HCONTRA | HCONTRA <;>
                      cases HCONTRA
                | step_return_1 =>
                    rename_i v_tgt v'_tgt m_tgt CAST_TGT FREE_TGT EVAL_TGT
                    have HV : v_tgt = v :=
                      Clight_eval_expr_determ a (Clight.globalenv prog) te tle
                        m v_tgt v EVAL_TGT EVAL
                    subst v_tgt
                    have HV' : v'_tgt = v' :=
                      Option.some.inj (CAST_TGT.symm.trans CAST)
                    subst v'_tgt
                    have HM : m_tgt = m' :=
                      Option.some.inj (FREE_TGT.symm.trans FREE_STACK)
                    subst m_tgt
                    have HC_VALID : is_call_cont (call_cont tcont) :=
                      call_cont_is_call_cont tcont
                    cases HC : call_cont tcont with
                    | Kstop =>
                        rw [HC] at SPLIT_CALL
                        simp only [split_cont, Prod.mk.injEq] at SPLIT_CALL
                        rcases SPLIT_CALL with ⟨HEAD_STOP, rfl⟩
                        cases MCONT
                        dsimp only at H
                        rw [Any.upcast_downcast] at H
                        unfold CRIS.unwrapU at H
                        rw [itreeS.bind_ret_l] at H
                        unfold InitI.is_int at H
                        apply paco4_unfold (_sim (Clight.semantics2 prog))
                          (sim_mon (Clight.semantics2 prog)) rr
                        get_tau
                        cases v' with
                        | Vundef =>
                            dsimp only at H
                            unfold compile_funbody at H
                            apply SimLEM.kill_by_ub (Γ := Γ) («Σ» := «Σ»)
                              (α := α) (β := β) (τ := τ)
                              (L := Clight.semantics2 prog) (X := Any.t)
                              (r := rr) (scopes := []) (thl := th)
                              (ktr := fun h => False.elim h)
                              (ktr' := fun x => Ret x)
                            simpa only [itreeS.bind_ret_r, triggerUB, unwrapU, impossibleU] using H
                        | Vint i =>
                            dsimp only at H
                            unfold compile_funbody at H
                            rw [SRed.ret, SBRed.ret, Red.ret] at H
                            rw [unfold_iterV]
                            unfold LModTr.handle_callE
                            dsimp only
                            rw [H]
                            dsimp only
                            have HOBSERVE_RET :
                                observe
                                    (Ret ((Vint i : val)↑ : Any.t) :
                                      Citree (lmodE (GRAUR «Σ»)) Any.t) =
                                  itreeF.RetF ((Vint i : val)↑ : Any.t) := by
                              simp only [Ret, observe_go]
                            rw [HOBSERVE_RET]
                            dsimp only
                            rw [ite_eq_left rfl]
                            unfold itreeV_itree
                            dsimp only
                            rw [itreeS.bind_tau, itreeS.bind_ret_l]
                            dsimp only
                            unfold LModTr.interp_stateE
                            rw [itreeS.interp_state_tau, itreeS.bind_tau]
                            apply paco4_fold
                            apply _sim._sim_intro
                            apply sim_def.sim_tau_src
                            rw [itreeS.interp_state_ret,
                              itreeS.bind_ret_l]
                            apply _sim._sim_intro
                            apply sim_def.sim_fin
                            exact Clight.final_state_intro i m'
                        | Vlong i =>
                            dsimp only at H
                            unfold compile_funbody at H
                            apply SimLEM.kill_by_ub (Γ := Γ) («Σ» := «Σ»)
                              (α := α) (β := β) (τ := τ)
                              (L := Clight.semantics2 prog) (X := Any.t)
                              (r := rr) (scopes := []) (thl := th)
                              (ktr := fun h => False.elim h)
                              (ktr' := fun x => Ret x)
                            simpa only [itreeS.bind_ret_r, triggerUB, unwrapU, impossibleU] using H
                        | Vfloat f =>
                            dsimp only at H
                            unfold compile_funbody at H
                            apply SimLEM.kill_by_ub (Γ := Γ) («Σ» := «Σ»)
                              (α := α) (β := β) (τ := τ)
                              (L := Clight.semantics2 prog) (X := Any.t)
                              (r := rr) (scopes := []) (thl := th)
                              (ktr := fun h => False.elim h)
                              (ktr' := fun x => Ret x)
                            simpa only [itreeS.bind_ret_r, triggerUB, unwrapU, impossibleU] using H
                        | Vsingle f =>
                            dsimp only at H
                            unfold compile_funbody at H
                            apply SimLEM.kill_by_ub (Γ := Γ) («Σ» := «Σ»)
                              (α := α) (β := β) (τ := τ)
                              (L := Clight.semantics2 prog) (X := Any.t)
                              (r := rr) (scopes := []) (thl := th)
                              (ktr := fun h => False.elim h)
                              (ktr' := fun x => Ret x)
                            simpa only [itreeS.bind_ret_r, triggerUB, unwrapU, impossibleU] using H
                        | Vptr b ofs =>
                            dsimp only at H
                            unfold compile_funbody at H
                            apply SimLEM.kill_by_ub (Γ := Γ) («Σ» := «Σ»)
                              (α := α) (β := β) (τ := τ)
                              (L := Clight.semantics2 prog) (X := Any.t)
                              (r := rr) (scopes := []) (thl := th)
                              (ktr := fun h => False.elim h)
                              (ktr' := fun x => Ret x)
                            simpa only [itreeS.bind_ret_r, triggerUB, unwrapU, impossibleU] using H
                    | Kseq s k =>
                        rw [HC] at HC_VALID
                        simp only [is_call_cont] at HC_VALID
                    | Kloop1 s1 s2 k =>
                        rw [HC] at HC_VALID
                        simp only [is_call_cont] at HC_VALID
                    | Kloop2 s1 s2 k =>
                        rw [HC] at HC_VALID
                        simp only [is_call_cont] at HC_VALID
                    | Kswitch k =>
                        rw [HC] at HC_VALID
                        simp only [is_call_cont] at HC_VALID
                    | Kcall oid f te0 tle0 k =>
                        rw [HC] at SPLIT_CALL
                        simp only [split_cont, Prod.mk.injEq] at SPLIT_CALL
                        rcases SPLIT_CALL with ⟨HEAD_STOP, rfl⟩
                        cases MCONT
                        rename_i tcont' opt e' le' ktr' REC ITR ME' ML' MAIN
                        subst ktr
                        dsimp only at H
                        rw [Any.upcast_downcast] at H
                        unfold CRIS.unwrapU at H
                        rw [itreeS.bind_ret_l] at H
                        apply paco4_unfold (_sim (Clight.semantics2 prog))
                          (sim_mon (Clight.semantics2 prog)) rr
                        get_tau
                        unfold compile_funbody at H
                        rw [itreeS.bind_tau] at H
                        rw [SimLEM.pull_tau] at H
                        get_tau
                        apply paco4_fold
                        apply _sim._sim_intro
                        apply sim_def.sim_noevent_tgt
                        · intro tr st_tgt' STEP
                          cases STEP <;> rfl
                        · exact ⟨E0,
                            State f Sskip k te0
                              (set_opttemp oid v' tle0) m',
                            Clight.step_returnstate v' oid f te0 tle0 k m'⟩
                        · intro st_tgt' STEP
                          cases STEP
                          apply _sim._sim_intro
                          apply sim_def.sim_progress
                          right
                          apply CIH
                          refine ⟨rfl, rfl, ?_⟩
                          apply match_states.match_states_intro res f
                            (Iris.Std.insert pstate MemI.v_mem
                              (some ((m' : mem)↑ : Any.t)))
                            e' te0 (set_opttemp_alist oid v' le')
                            (set_opttemp oid v' tle0) Sskip m' k th
                            tcont' opt ktr'
                          · exact MGE
                          · exact MCE
                          · exact ME'
                          · apply match_update_le
                            exact ML'
                          · apply Iris.Std.LawfulPartialMap.all_insert
                            · exact ⟨_, rfl⟩
                            · exact WF
                          · exact Iris.Std.lookup_insert
                          · exact WFMS
                          · exact WFPUBLIC
                          · exact MAIN
                          · exact REC
                          · unfold compile_funbody
                            exact H
                | step_skip_break_switch _ _ _ _ _ _ SKIP_OR_BREAK =>
                    rcases SKIP_OR_BREAK with HCONTRA | HCONTRA <;>
                      cases HCONTRA
      | Sswitch a ls =>
          rw [itreeS.unfold_iter] at THMATCH
          simp only [handle_runtime_env] at THMATCH
          normalize
          use_lemma (step_eval_expr (Γ := Γ) («Σ» := «Σ») (α := α)
            (β := β) (τ := τ) res)
          rename_i b_eval v EVAL
          normalize
          removeUB
          rename_i switchResult n SWITCH
          unfold compile_funbody at H
          rw [SimLEM.pull_tau] at H
          get_tau
          apply paco4_fold
          apply _sim._sim_intro
          apply sim_def.sim_noevent_tgt
          · intro tr st_tgt' STEP
            cases STEP <;> rfl
          · exact ⟨E0,
              State tf (seq_of_labeled_statement (select_switch n ls))
                (Kswitch tcont) te tle m,
              Clight.step_switch tf a ls tcont te tle m v n EVAL SWITCH⟩
          · intro st_tgt' STEP
            cases STEP
            · rename_i SKIP_OR_CONTINUE
              rcases SKIP_OR_CONTINUE with HCONTRA | HCONTRA <;>
                cases HCONTRA
            · rename_i v_tgt n_tgt SWITCH_TGT EVAL_TGT
              have HV : v_tgt = v :=
                Clight_eval_expr_determ a (Clight.globalenv prog) te tle m
                  v_tgt v EVAL_TGT EVAL
              subst v_tgt
              have HN : n_tgt = n :=
                Option.some.inj (SWITCH_TGT.symm.trans SWITCH)
              subst n_tgt
              apply _sim._sim_intro
              apply sim_def.sim_progress
              right
              apply CIH
              refine ⟨rfl, rfl, ?_⟩
              apply match_states.match_states_intro res tf pstate e te le tle
                (seq_of_labeled_statement (select_switch n ls)) m
                (Kswitch tcont) th (Kswitch tcont_head) opttail ktr
              · exact MGE
              · exact MCE
              · exact ME
              · exact ML
              · exact WF
              · exact PSTATE
              · exact WFMS
              · exact WFPUBLIC
              · simp only [split_cont]
                rw [DCONT]
              · exact MCONT
              · unfold compile_funbody interp_runtime_env
                rw [itreeS.bind_bind]
                exact H
            · rename_i SKIP_OR_BREAK
              rcases SKIP_OR_BREAK with HCONTRA | HCONTRA <;>
                cases HCONTRA
      | Slabel lbl s =>
          rw [itreeS.unfold_iter] at THMATCH
          simp only [handle_runtime_env] at THMATCH
          normalize
          rw [SimLEM.pull_tau] at THMATCH
          get_tau
          apply paco4_fold
          apply _sim._sim_intro
          apply sim_def.sim_noevent_tgt
          · intro tr st_tgt' STEP
            cases STEP <;> rfl
          · exact ⟨E0, State tf s tcont te tle m,
              Clight.step_label _ _ _ _ _ _ _⟩
          · intro st_tgt' STEP
            cases STEP
            · rename_i SKIP_OR_CONTINUE
              rcases SKIP_OR_CONTINUE with HCONTRA | HCONTRA <;>
                cases HCONTRA
            · rename_i SKIP_OR_BREAK
              rcases SKIP_OR_BREAK with HCONTRA | HCONTRA <;>
                cases HCONTRA
            · apply _sim._sim_intro
              apply sim_def.sim_progress
              right
              apply CIH
              refine ⟨rfl, rfl, ?_⟩
              apply match_states.match_states_intro res tf pstate e te le tle
                s m tcont th tcont_head opttail ktr
              · exact MGE
              · exact MCE
              · exact ME
              · exact ML
              · exact WF
              · exact PSTATE
              · exact WFMS
              · exact WFPUBLIC
              · exact DCONT
              · exact MCONT
              · unfold compile_funbody interp_runtime_env
                rw [itreeS.bind_bind]
                exact H
      | Sgoto lbl =>
          rw [itreeS.unfold_iter] at THMATCH
          simp only [handle_runtime_env] at THMATCH
          normalize
          removeUB
          rename_i findResult sc FIND_HEAD
          rcases sc with ⟨s, c⟩
          normalize
          rw [SimLEM.pull_tau] at THMATCH
          get_tau
          obtain ⟨k, FIND_FULL⟩ :=
            find_label_exists tf.fn_body c (call_cont tcont) s lbl Kstop
              FIND_HEAD
          apply paco4_fold
          apply _sim._sim_intro
          apply sim_def.sim_noevent_tgt
          · intro tr st_tgt' STEP
            cases STEP <;> rfl
          · exact ⟨E0, State tf s k te tle m,
              Clight.step_goto tf lbl tcont te tle m s k FIND_FULL⟩
          · intro st_tgt' STEP
            cases STEP
            · rename_i SKIP_OR_CONTINUE
              rcases SKIP_OR_CONTINUE with HCONTRA | HCONTRA <;>
                cases HCONTRA
            · rename_i SKIP_OR_BREAK
              rcases SKIP_OR_BREAK with HCONTRA | HCONTRA <;>
                cases HCONTRA
            · rename_i s_tgt k_tgt FIND_TGT
              have HPAIR : (s_tgt, k_tgt) = (s, k) :=
                Option.some.inj (FIND_TGT.symm.trans FIND_FULL)
              cases HPAIR
              apply _sim._sim_intro
              apply sim_def.sim_progress
              right
              apply CIH
              refine ⟨rfl, rfl, ?_⟩
              apply match_states.match_states_intro res tf pstate e te le tle
                s m k th c opttail ktr
              · exact MGE
              · exact MCE
              · exact ME
              · exact ML
              · exact WF
              · exact PSTATE
              · exact WFMS
              · exact WFPUBLIC
              · exact split_find_label_split tf.fn_body tcont tcont_head
                  opttail lbl s c k DCONT FIND_HEAD FIND_FULL
              · exact MCONT
              · unfold compile_funbody interp_runtime_env
                rw [itreeS.bind_bind]
                exact H
  exact HCO false false ist cst ⟨rfl, rfl, MATCH⟩

end PROOF

end

end ClightPlus
