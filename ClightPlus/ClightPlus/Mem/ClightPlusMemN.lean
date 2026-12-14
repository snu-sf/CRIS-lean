/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Mem.ClightPlusMemA
public import ClightPlus.Mem.ClightPlusMemI

@[expose] public section

/-! # Concrete N memory with ownership contracts

Port of the pinned `mem/ClightPlusMemN.v`. Each registered operation keeps its
concrete N body and receives the existing memory contract.
-/

namespace ClightPlus
open CRIS itreeS Iris BI Iris.Std

noncomputable section
namespace MemN

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

def scopes := MemI.scopes
def v_mem := MemI.v_mem

def init_mem (genv : GEnv.t.{0}) := MemI.init_mem_mode («Σ» := «Σ») genv .N
def salloc := MemI.salloc_mode («Σ» := «Σ») .N
def sfree := MemI.sfree_mode («Σ» := «Σ») .N
def load := MemI.load_mode («Σ» := «Σ») .N
def store := MemI.store_mode («Σ» := «Σ») .N
def sub_ptr := MemI.sub_ptr_mode («Σ» := «Σ») .N
def cmp_ptr := MemI.cmp_ptr_mode («Σ» := «Σ») .N
def get_valid_ptr := MemI.get_valid_ptr_mode («Σ» := «Σ») .N
def non_null := MemI.non_null_mode («Σ» := «Σ») .N
def malloc := MemI.malloc_mode («Σ» := «Σ») .N
def free := MemI.free_mode («Σ» := «Σ») .N
def memcpy := MemI.memcpy_mode («Σ» := «Σ») .N
def capture := MemI.capture_mode («Σ» := «Σ») .N

@[rocq_alias MemN.fnsems]
def fnsems (genv : GEnv.t.{0}) : fnsemmap.{0} «Σ» :=
  PartialMap.ofList
    [(fname.funid (fn_name MemName.init_mem),
        some (msk_scp scopes msk_true,
          (fsp_some (MemA.init_mem_spec («Σ» := «Σ») genv),
            cfunN MemName.init_mem (init_mem genv)))),
     (fname.funid (fn_name MemName.salloc),
        some (msk_scp scopes msk_true,
          (fsp_some (MemA.salloc_spec («Σ» := «Σ»)),
            cfunN MemName.salloc (salloc)))),
     (fname.funid (fn_name MemName.sfree),
        some (msk_scp scopes msk_true,
          (fsp_some (MemA.sfree_spec («Σ» := «Σ»)),
            cfunN MemName.sfree (sfree)))),
     (fname.funid (fn_name MemName.load),
        some (msk_scp scopes msk_true,
          (fsp_some (MemA.load_spec («Σ» := «Σ»)),
            cfunN MemName.load (load)))),
     (fname.funid (fn_name MemName.store),
        some (msk_scp scopes msk_true,
          (fsp_some (MemA.store_spec («Σ» := «Σ»)),
            cfunN MemName.store (store)))),
     (fname.funid (fn_name MemName.sub_ptr),
        some (msk_scp scopes msk_true,
          (fsp_some (MemA.sub_ptr_spec («Σ» := «Σ»)),
            cfunN MemName.sub_ptr (sub_ptr)))),
     (fname.funid (fn_name MemName.cmp_ptr),
        some (msk_scp scopes msk_true,
          (fsp_some (MemA.cmp_ptr_spec («Σ» := «Σ»)),
            cfunN MemName.cmp_ptr (cmp_ptr)))),
     (fname.funid (fn_name MemName.get_valid_ptr),
        some (msk_scp scopes msk_true,
          (fsp_some (MemA.get_valid_ptr_spec («Σ» := «Σ»)),
            cfunN MemName.get_valid_ptr (get_valid_ptr)))),
     (fname.funid (fn_name MemName.non_null),
        some (msk_scp scopes msk_true,
          (fsp_some (MemA.non_null_spec («Σ» := «Σ»)),
            cfunN MemName.non_null (non_null)))),
     (fname.funid (fn_name MemName.malloc),
        some (msk_scp scopes msk_true,
          (fsp_some (MemA.malloc_spec («Σ» := «Σ»)),
            cfunN MemName.malloc (malloc)))),
     (fname.funid (fn_name MemName.free),
        some (msk_scp scopes msk_true,
          (fsp_some (MemA.free_spec («Σ» := «Σ»)),
            cfunN MemName.free (free)))),
     (fname.funid (fn_name MemName.memcpy),
        some (msk_scp scopes msk_true,
          (fsp_some (MemA.memcpy_spec («Σ» := «Σ»)),
            cfunN MemName.memcpy (memcpy)))),
     (fname.funid (fn_name MemName.capture),
        some (msk_scp scopes msk_true,
          (fsp_some (MemA.capture_spec («Σ» := «Σ»)),
            cfunN MemName.capture (capture))))]

private theorem fnsems_lookup_mask (genv : GEnv.t.{0})
    {fno : fname} {x : fnsem_type.{0} «Σ»} :
    PartialMap.get? (fnsems genv) fno = some (some x) →
      x.1 = msk_scp scopes msk_true := by
  intro hx
  unfold fnsems at hx
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_Some] at hx
  rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
  · injection hx with hx
    subst x
    rfl
  change PartialMap.get? (∅ : fnsemmap.{0} «Σ») fno = some (some x) at hx
  rw [Iris.Std.lookup_empty] at hx
  cases hx

@[rocq_alias MemN.Mod]
def Mod (genv : GEnv.t.{0}) : SMod.t.{0} «Σ» :=
  { scopes := scopes
    fnsems := fnsems genv
    initial_st := MemI.initial_st genv
    sorted_scopes := by
      unfold scopes MemI.scopes
      prove_nodup
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      cases hlookup : PartialMap.get?
          (fnsems («Σ» := «Σ») genv) fno with
      | none =>
          simp [hlookup] at hx
      | some opt =>
          cases opt with
          | none =>
              simp [hlookup] at hx
          | some y =>
              simp [hlookup] at hx
              subst x
              have hmask := fnsems_lookup_mask
                genv hlookup
              rw [hmask]
              constructor
              · intro k v hmaskEvent
                simp [msk_scp] at hmaskEvent
                exact of_decide_eq_true hmaskEvent
              · intro k hmaskEvent
                simp [msk_scp] at hmaskEvent
                exact of_decide_eq_true hmaskEvent
    well_scoped_init := (MemI.Mod_mode («Σ» := «Σ») genv .N).well_scoped_init
    nodup_init := (MemI.Mod_mode («Σ» := «Σ») genv .N).nodup_init }

def sp (genv : GEnv.t.{0}) : specmap.{0} «Σ» := MemA.sp genv

def t (genv : GEnv.t.{0}) (Sp : specmap.{0} «Σ») : CRIS.Mod.t.{0} «Σ» :=
  SMod.to_mod (Γ := Γ) (β := β) Sp (Mod genv)

end MemN
end
end ClightPlus
