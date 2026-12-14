/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Compiler.ClightPlusExprgen
public import ClightPlus.Mem.ClightPlusMemI
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # ClightPlus source/target environment matching

Lean port of `compiler_proof/ClightPlusMatchEnv.v`.
-/

namespace ClightPlus

open CRIS itreeS
open Iris BI Iris.Std
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

@[rocq_alias compile_funbody]
def compile_funbody (x : itree (crisE.{0} «Σ») Any.t.{0}) :
    itree (lmodE.{0} (GRAUR «Σ»)) Any.t.{0} :=
  ModTr.trans Any.t.{0}
    (SB.sandbox (msk_real (msk_scp [] msk_true))
      (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅ x))

@[rocq_alias match_genv]
inductive match_genv (genv : GEnv.t.{0})
    (tge : Genv.t Clight.fundef Ctypes.type) : Prop where
  | match_genv_intro
      (WFSK : GEnv.wf genv)
      (MGE : ∀ str idx,
        (CEnv.load_genvenv genv).id2blk str = some idx →
        Genv.find_symbol tge (Clightdefs.ident_of_string str) =
          some (Pos.of_succ_nat idx))
      (ELEM : ∀ (s : String) (n : Nat)
          (gd : globdef Clight.fundef Ctypes.type),
        genv[n]? = some (s, gd↑) →
        Genv.find_def tge (Pos.of_succ_nat n) = some gd)
      (MGE_REV : ∀ id b,
        Genv.find_symbol tge id = some b →
        (CEnv.load_genvenv genv).id2blk
          (Clightdefs.string_of_ident id) = some (Nat.pred b.toNat)) :
      match_genv genv tge

@[rocq_alias match_tenv]
inductive match_tenv : cp_tenv → Clight.temp_env → Prop where
  | match_tenv_intro (sle : cp_tenv) (tle : Clight.temp_env)
      (ML : ∀ id sv,
        alist_find id sle = some sv → PTree.get id tle = some sv) :
      match_tenv sle tle

@[rocq_alias match_env]
inductive match_env : cp_env → Clight.env → Prop where
  | match_env_intro (se : cp_env) (te : Clight.env)
      (ENVWF : (se.map Prod.fst).Nodup)
      (ME : ∀ k,
        PTree.get k te = PTree.get k (PTree_Properties.of_list se)) :
      match_env se te

@[rocq_alias env_match_envq_set]
theorem env_match_envq_set (te : Clight.env) (se : cp_env)
    (ME : match_env se te) :
    ∀ a, a ∈ PTree.elements te ↔ a ∈ se := by
  intro a
  rcases a with ⟨k, v⟩
  cases ME with
  | match_env_intro ENVWF HME =>
      constructor
      · intro H
        have Hget := PTree.elements_complete te k v H
        rw [HME k] at Hget
        exact PTree_Properties.in_of_list se k v Hget
      · intro H
        apply PTree.elements_correct
        rw [HME k]
        exact PTree_Properties.of_list_norepet se k v ENVWF H

@[rocq_alias env_match_some]
theorem env_match_some (e : cp_env) (te : Clight.env) (b : block)
    (ty : Ctypes.type) (i : ident) (ME : match_env e te) :
    alist_find i e = some (b, ty) → PTree.get i te = some (b, ty) := by
  intro H
  cases ME with
  | match_env_intro ENVWF HME =>
      rw [HME i]
      apply PTree_Properties.of_list_norepet e i (b, ty) ENVWF
      exact alist_find_some i e (b, ty) H

@[rocq_alias env_match_none]
theorem env_match_none (e : cp_env) (te : Clight.env) (i : ident)
    (ME : match_env e te) :
    alist_find i e = none → PTree.get i te = none := by
  intro H
  cases Hget : PTree.get i te with
  | none => rfl
  | some v =>
      exfalso
      cases ME with
      | match_env_intro ENVWF HME =>
          rw [HME i] at Hget
          have Hin := PTree_Properties.in_of_list e i v Hget
          exact alist_find_none i e H v Hin

@[rocq_alias match_cenv]
inductive match_cenv : cp_cenv → Ctypes.composite_env → Prop where
  | match_cenv_intro (sce : cp_cenv) (tce : Ctypes.composite_env)
      (MCE : ∀ i co,
        (i, co) ∈ PTree.elements tce ↔ alist_find i sce = some co) :
      match_cenv sce tce

@[rocq_alias cenv_match_some]
theorem cenv_match_some (ce : cp_cenv) (tce : Ctypes.composite_env)
    (co : Ctypes.composite) (i : ident) (MCE : match_cenv ce tce) :
    alist_find i ce = some co → PTree.get i tce = some co := by
  intro H
  apply PTree.elements_complete
  cases MCE with
  | match_cenv_intro HMCE =>
      exact (HMCE i co).2 H

@[rocq_alias cenv_match_none]
theorem cenv_match_none (ce : cp_cenv) (tce : Ctypes.composite_env)
    (i : ident) (MCE : match_cenv ce tce) :
    alist_find i ce = none → PTree.get i tce = none := by
  intro H
  cases Hget : PTree.get i tce with
  | none => rfl
  | some co =>
      exfalso
      have Hin := PTree.elements_correct tce i co Hget
      cases MCE with
      | match_cenv_intro HMCE =>
          have Hfind := (HMCE i co).1 Hin
          rw [H] at Hfind
          contradiction

@[rocq_alias has_mem_funs]
inductive has_mem_funs (ms : LMod.t.{0} (GRAUR «Σ»)) : Prop where
  | has_all
      (SALLOC :
        PartialMap.get? (LMod.fnsems ms) (fid MemName.salloc) =
          some (ModTr.trans_fnsem
            (SB.sandbox_body
              (msk_real (msk_scp MemI.scopes msk_true),
                fun i : Any.t.{0} =>
                  Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                    (cfunU (fntyp _root_.Int block) MemI.salloc i))))))
      (SFREE :
        PartialMap.get? (LMod.fnsems ms) (fid MemName.sfree) =
          some (ModTr.trans_fnsem
            (SB.sandbox_body
              (msk_real (msk_scp MemI.scopes msk_true),
                fun i : Any.t.{0} =>
                  Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                    (cfunU (fntyp (Option block × _root_.Int) Unit)
                      MemI.sfree i))))))
      (LOAD :
        PartialMap.get? (LMod.fnsems ms) (fid MemName.load) =
          some (ModTr.trans_fnsem
            (SB.sandbox_body
              (msk_real (msk_scp MemI.scopes msk_true),
                fun i : Any.t.{0} =>
                  Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                    (cfunU (fntyp (memory_chunk × val) val)
                      MemI.load i))))))
      (STORE :
        PartialMap.get? (LMod.fnsems ms) (fid MemName.store) =
          some (ModTr.trans_fnsem
            (SB.sandbox_body
              (msk_real (msk_scp MemI.scopes msk_true),
                fun i : Any.t.{0} =>
                  Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                    (cfunU (fntyp (memory_chunk × val × val) Unit)
                      MemI.store i))))))
      (MEMCPY :
        PartialMap.get? (LMod.fnsems ms) (fid MemName.memcpy) =
          some (ModTr.trans_fnsem
            (SB.sandbox_body
              (msk_real (msk_scp MemI.scopes msk_true),
                fun i : Any.t.{0} =>
                  Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                    (cfunU (fntyp (_root_.Int × _root_.Int × List val) val)
                      MemI.memcpy i))))))
      (SUBPTR :
        PartialMap.get? (LMod.fnsems ms) (fid MemName.sub_ptr) =
          some (ModTr.trans_fnsem
            (SB.sandbox_body
              (msk_real (msk_scp MemI.scopes msk_true),
                fun i : Any.t.{0} =>
                  Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                    (cfunU (fntyp (_root_.Int × val × val) val)
                      MemI.sub_ptr i))))))
      (CMPPTR :
        PartialMap.get? (LMod.fnsems ms) (fid MemName.cmp_ptr) =
          some (ModTr.trans_fnsem
            (SB.sandbox_body
              (msk_real (msk_scp MemI.scopes msk_true),
                fun i : Any.t.{0} =>
                  Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                    (cfunU (fntyp (comparison × val × val) Bool)
                      MemI.cmp_ptr i))))))
      (NONNULL :
        PartialMap.get? (LMod.fnsems ms) (fid MemName.non_null) =
          some (ModTr.trans_fnsem
            (SB.sandbox_body
              (msk_real (msk_scp MemI.scopes msk_true),
                fun i : Any.t.{0} =>
                  Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                    (cfunU (fntyp val Bool) MemI.non_null i))))))
      (MALLOC :
        PartialMap.get? (LMod.fnsems ms) (fid MemName.malloc) =
          some (ModTr.trans_fnsem
            (SB.sandbox_body
              (msk_real (msk_scp MemI.scopes msk_true),
                fun i : Any.t.{0} =>
                  Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                    (cfunU (fntyp (List val) val) MemI.malloc i))))))
      (FREE :
        PartialMap.get? (LMod.fnsems ms) (fid MemName.free) =
          some (ModTr.trans_fnsem
            (SB.sandbox_body
              (msk_real (msk_scp MemI.scopes msk_true),
                fun i : Any.t.{0} =>
                  Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                    (cfunU (fntyp (List val) val) MemI.free i))))))
      (CAPTURE :
        PartialMap.get? (LMod.fnsems ms) (fid MemName.capture) =
          some (ModTr.trans_fnsem
            (SB.sandbox_body
              (msk_real (msk_scp MemI.scopes msk_true),
                fun i : Any.t.{0} =>
                  Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                    (cfunU (fntyp (List val) val) MemI.capture i))))))
      (GETPTR :
        PartialMap.get? (LMod.fnsems ms) (fid MemName.get_valid_ptr) =
          some (ModTr.trans_fnsem
            (SB.sandbox_body
              (msk_real (msk_scp MemI.scopes msk_true),
                fun i : Any.t.{0} =>
                  Tau (SModTr.trans (Γ := Γ) (α := α) (β := β) ∅
                    (cfunU (fntyp val (block × ptrofs))
                      MemI.get_valid_ptr i)))))) :
      has_mem_funs ms

end

end ClightPlus
