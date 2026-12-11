/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.ImpSystem.Mem.MemHeader
public import CRIS.Library.Prophecy.ProphecyHeader
public import CRIS.Library.Helping.HelpingHeader
public import CRIS.Filter.CallFilter
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Concrete memory module

Lean port of `sequential/imp_system/mem/MemI.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

namespace Mem

@[rocq_alias Mem.t]
structure t.{g} : Type g where
  cnts : mblock → ptrofs → Option val.{g}
  nb : mblock

@[rocq_alias Mem.wf]
def wf (m0 : t.{g}) : Prop :=
  ∀ blk ofs (LT : blk < m0.nb), m0.cnts blk ofs = none

@[rocq_alias Mem.alloc]
def alloc (m : t.{g}) (sz : Int) : mblock × t.{g} :=
  (m.nb,
    { cnts := update m.cnts m.nb
        (fun ofs => if (0 : Int) ≤ ofs ∧ ofs < sz then some Vundef else none)
      nb := m.nb + 1 })

@[rocq_alias Mem.empty]
def empty : t.{g} :=
  { cnts := fun _ _ => none
    nb := 0 }

@[rocq_alias Mem.free]
def free (m0 : t.{g}) : mblock × ptrofs → Option t.{g}
  | (b, ofs) =>
      match m0.cnts b ofs with
      | some _ =>
          some
            { cnts := update m0.cnts b (update (m0.cnts b) ofs none)
              nb := m0.nb }
      | none => none

@[rocq_alias Mem.load]
def load (m0 : t.{g}) : mblock × ptrofs → Option val.{g}
  | (b, ofs) => m0.cnts b ofs

@[rocq_alias Mem.store]
def store (m0 : t.{g}) : mblock × ptrofs → val.{g} → Option t.{g}
  | (b, ofs), v =>
      match m0.cnts b ofs with
      | some _ =>
          some
            { cnts := fun _b _ofs =>
                if b = _b ∧ ofs = _ofs then some v else m0.cnts _b _ofs
              nb := m0.nb }
      | none => none

@[rocq_alias Mem.valid_ptr]
def valid_ptr (m0 : t.{g}) : mblock × ptrofs → Bool
  | (b, ofs) =>
      match m0.cnts b ofs with
      | some _ => true
      | none => false

@[rocq_alias Mem.load_mem]
def load_mem (genv : GEnv.t.{g}) : t.{g} :=
  { cnts := fun blk ofs =>
      match genv[blk]? with
      | some (g, gd) =>
          match Any.downcast (T := gdef.{g}) gd with
          | some Gfun => none
          | some (Gvar gv) => if ofs = 0 then some (Vint gv.down) else none
          | none => none
      | none => none
    nb := genv.length }

@[rocq_alias Mem.mem_pad]
def mem_pad (m : t.{g}) (delta : Nat) : t.{g} :=
  { cnts := m.cnts
    nb := m.nb + delta }

@[rocq_alias Mem.vcmp]
def vcmp (m0 : t.{g}) : val.{g} → val.{g} → Option Bool
  | Vint x, Vint y => some (x = y)
  | Vptr (x, xofs), Vptr (y, yofs) =>
      if valid_ptr m0 (x, xofs) && valid_ptr m0 (y, yofs) then
        some (x = y ∧ xofs = yofs)
      else
        none
  | Vptr (x, xofs), Vint y =>
      if valid_ptr m0 (x, xofs) && decide (y = 0) then some false else none
  | Vint x, Vptr (y, yofs) =>
      if valid_ptr m0 (y, yofs) && decide (x = 0) then some false else none
  | _, _ => none

end Mem

namespace MemI

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]

@[rocq_alias MemI.scopes]
def scopes : List String := ["Mem"]

@[rocq_alias MemI.v_mem]
def v_mem : key := "Mem" ↯ "mem"

@[rocq_alias MemI.alloc]
def alloc (arg : List val.{g+1}) : itree (crisE.{g+1} «Σ») val.{g+1} :=
  sz <- ((pargs [Tint] arg)?) ;;
  mem <- cgetU (E := crisE.{g+1} «Σ») (T := Mem.t.{g+1}) v_mem ;;
  if (0 : Int) ≤ 8 * sz.down ∧ 8 * sz.down < modulus_64 then
    delta <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
      EventNat.{g+1} (coreE.Choose EventNat.{g+1}) ;;
    let mem0 : Mem.t.{g+1} := Mem.mem_pad mem delta.down
    let (blk, mem1) := Mem.alloc mem0 sz.down
    cput (E := crisE.{g+1} «Σ») (T := Mem.t.{g+1}) v_mem mem1 ;;;
    Ret (E := crisE.{g+1} «Σ») (R := val.{g+1}) (Vptr (blk, 0))
  else
    triggerUB (E := crisE.{g+1} «Σ») (A := val.{g+1})

@[rocq_alias MemI.free]
def free (arg : List val.{g+1}) : itree (crisE.{g+1} «Σ») val.{g+1} :=
  bofs <- ((pargs [Tptr] arg)?) ;;
  mem <- cgetU (E := crisE.{g+1} «Σ») (T := Mem.t.{g+1}) v_mem ;;
  mem1 <- ((Mem.free mem bofs.down)?) ;;
  cput (E := crisE.{g+1} «Σ») (T := Mem.t.{g+1}) v_mem mem1 ;;;
  Ret (E := crisE.{g+1} «Σ») (R := val.{g+1}) (Vint 0)

@[rocq_alias MemI.load]
def load (arg : List val.{g+1}) : itree (crisE.{g+1} «Σ») val.{g+1} :=
  bofs <- ((pargs [Tptr] arg)?) ;;
  mem <- cgetU (E := crisE.{g+1} «Σ») (T := Mem.t.{g+1}) v_mem ;;
  v <- ((Mem.load mem bofs.down)?) ;;
  Ret (E := crisE.{g+1} «Σ») (R := val.{g+1}) v

@[rocq_alias MemI.store]
def store (arg : List val.{g+1}) : itree (crisE.{g+1} «Σ») val.{g+1} :=
  parsed <- ((pargs [Tptr, Tuntyped] arg)?) ;;
  let bofs := parsed.1.down
  let v := parsed.2
  mem <- cgetU (E := crisE.{g+1} «Σ») (T := Mem.t.{g+1}) v_mem ;;
  mem1 <- ((Mem.store mem bofs v)?) ;;
  cput (E := crisE.{g+1} «Σ») (T := Mem.t.{g+1}) v_mem mem1 ;;;
  Ret (E := crisE.{g+1} «Σ») (R := val.{g+1}) (Vint 0)

@[rocq_alias MemI.cmp]
def cmp (arg : List val.{g+1}) : itree (crisE.{g+1} «Σ») val.{g+1} :=
  parsed <- ((pargs [Tuntyped, Tuntyped] arg)?) ;;
  let v0 := parsed.1
  let v1 := parsed.2
  mem <- cgetU (E := crisE.{g+1} «Σ») (T := Mem.t.{g+1}) v_mem ;;
  b <- ((Mem.vcmp mem v0 v1)?) ;;
  Ret (E := crisE.{g+1} «Σ») (R := val.{g+1}) (Vint (if b then 1 else 0))

@[rocq_alias MemI.cas]
def cas (arg : List val.{g+1}) : itree (crisE.{g+1} «Σ») val.{g+1} :=
  parsed <- ((pargs [Tptr, Tuntyped, Tuntyped] arg)?) ;;
  let bofs := parsed.1.down
  let v_old := parsed.2.1
  let v_new := parsed.2.2
  v_cur <- ccallU (E := crisE.{g+1} «Σ») MemHdr.load.{g+1} [Vptr bofs] ;;
  succ <- ccallU (E := crisE.{g+1} «Σ») MemHdr.cmp.{g+1} [v_cur, v_old] ;;
  (if succ = Vint 1 then
      ccallU (E := crisE.{g+1} «Σ») MemHdr.store.{g+1} [Vptr bofs, v_new]
    else
      Ret (E := crisE.{g+1} «Σ») (R := val.{g+1}) Vundef) ;;;
  Ret (E := crisE.{g+1} «Σ») (R := val.{g+1}) v_cur

@[rocq_alias MemI.mask]
def mask : emask.{g+1} «Σ» :=
  msk_real (msk_scp scopes (CFilter.msk_filter_in MemHdr.exports msk_true))

@[rocq_alias MemI.fnsems]
def fnsems : fnsemmap.{g+1} «Σ» :=
  PartialMap.ofList
    [(fname.funid (fn_name MemHdr.alloc.{g+1}),
        some (mask, (none, cfunU (E := crisE.{g+1} «Σ») MemHdr.alloc.{g+1} alloc))),
     (fname.funid (fn_name MemHdr.free.{g+1}),
        some (mask, (none, cfunU (E := crisE.{g+1} «Σ») MemHdr.free.{g+1} free))),
     (fname.funid (fn_name MemHdr.load.{g+1}),
        some (mask, (none, cfunU (E := crisE.{g+1} «Σ») MemHdr.load.{g+1} load))),
     (fname.funid (fn_name MemHdr.store.{g+1}),
        some (mask, (none, cfunU (E := crisE.{g+1} «Σ») MemHdr.store.{g+1} store))),
     (fname.funid (fn_name MemHdr.cmp.{g+1}),
        some (mask, (none, cfunU (E := crisE.{g+1} «Σ») MemHdr.cmp.{g+1} cmp))),
     (fname.funid (fn_name MemHdr.cas.{g+1}),
        some (mask, (none, cfunU (E := crisE.{g+1} «Σ») MemHdr.cas.{g+1} cas)))]

private theorem fnsems_lookup_mask {fno : fname} {x : fnsem_type.{g+1} «Σ»} :
    PartialMap.get? (fnsems («Σ» := «Σ»)) fno = some (some x) →
      x.1 = mask («Σ» := «Σ») := by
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
  change PartialMap.get? (∅ : fnsemmap.{g+1} «Σ») fno = some (some x) at hx
  rw [Iris.Std.lookup_empty] at hx
  cases hx

private theorem mem_exports_not_prophecy (mn fn : String) :
    fn ∈ MemHdr.exports → fn ∉ Prophecy.exports mn := by
  intro hmem hprop
  unfold MemHdr.exports at hmem
  rw [← LawfulSet.mem_ofList (S := GSet String)] at hmem
  simp [MemHdr.alloc, MemHdr.free, MemHdr.load, MemHdr.store, MemHdr.cmp,
    MemHdr.cas, fnsig, fn_name] at hmem
  unfold Prophecy.exports at hprop
  rw [← LawfulSet.mem_ofList (S := GSet String)] at hprop
  simp [Prophecy.«new», Prophecy.resolve, Prophecy.close, fnsig, fn_name] at hprop
  rcases hmem with hmem | hmem | hmem | hmem | hmem | hmem <;>
    subst fn <;>
    rcases hprop with hprop | hprop | hprop <;>
      have hlist := congrArg String.toList hprop <;>
      simp [String.toList_append] at hlist

private theorem mem_exports_not_helping (mn fn : String) :
    fn ∈ MemHdr.exports → fn ∉ Helping.exports mn := by
  intro hmem hhelp
  unfold MemHdr.exports at hmem
  rw [← LawfulSet.mem_ofList (S := GSet String)] at hmem
  simp [MemHdr.alloc, MemHdr.free, MemHdr.load, MemHdr.store, MemHdr.cmp,
    MemHdr.cas, fnsig, fn_name] at hmem
  unfold Helping.exports at hhelp
  rw [← LawfulSet.mem_ofList (S := GSet String)] at hhelp
  simp [Helping.run, Helping.help] at hhelp
  rcases hmem with hmem | hmem | hmem | hmem | hmem | hmem <;>
    subst fn <;>
    rcases hhelp with hhelp | hhelp <;>
      have hlist := congrArg String.toList hhelp <;>
      simp [String.toList_append] at hlist

private theorem msk_filter_out_prophecy_mask (mn : String) :
    CFilter.msk_filter_out (Prophecy.exports mn) (mask («Σ» := «Σ»)) =
      mask («Σ» := «Σ») := by
  funext X e
  cases e with
  | inl1 ag =>
      rfl
  | inr1 rest =>
      cases rest with
      | inl1 c =>
          cases c with
          | Call fn arg =>
              by_cases hmem : fn ∈ MemHdr.exports
              · have hnot := mem_exports_not_prophecy mn fn hmem
                simp [CFilter.msk_filter_out, mask, msk_real, msk_scp,
                  CFilter.msk_filter_in, hmem, hnot, msk_true, bool_decide_True]
              · simp [CFilter.msk_filter_out, mask, msk_real, msk_scp,
                  CFilter.msk_filter_in, hmem, msk_true, bool_decide_False]
          | Spawn fn arg =>
              by_cases hmem : fn ∈ MemHdr.exports
              · have hnot := mem_exports_not_prophecy mn fn hmem
                simp [CFilter.msk_filter_out, mask, msk_real, msk_scp,
                  CFilter.msk_filter_in, hmem, hnot, msk_true, bool_decide_True]
              · simp [CFilter.msk_filter_out, mask, msk_real, msk_scp,
                  CFilter.msk_filter_in, hmem, msk_true, bool_decide_False]
          | Yield tid =>
              rfl
          | GetTid =>
              rfl
      | inr1 rest =>
          cases rest with
          | inl1 pg =>
              rfl
          | inr1 core =>
              cases core <;> simp [CFilter.msk_filter_out, mask, msk_real]

private theorem msk_filter_out_helping_mask (mn : String) :
    CFilter.msk_filter_out (Helping.exports mn) (mask («Σ» := «Σ»)) =
      mask («Σ» := «Σ») := by
  funext X e
  cases e with
  | inl1 ag =>
      rfl
  | inr1 rest =>
      cases rest with
      | inl1 c =>
          cases c with
          | Call fn arg =>
              by_cases hmem : fn ∈ MemHdr.exports
              · have hnot := mem_exports_not_helping mn fn hmem
                simp [CFilter.msk_filter_out, mask, msk_real, msk_scp,
                  CFilter.msk_filter_in, hmem, hnot, msk_true, bool_decide_True]
              · simp [CFilter.msk_filter_out, mask, msk_real, msk_scp,
                  CFilter.msk_filter_in, hmem, msk_true, bool_decide_False]
          | Spawn fn arg =>
              by_cases hmem : fn ∈ MemHdr.exports
              · have hnot := mem_exports_not_helping mn fn hmem
                simp [CFilter.msk_filter_out, mask, msk_real, msk_scp,
                  CFilter.msk_filter_in, hmem, hnot, msk_true, bool_decide_True]
              · simp [CFilter.msk_filter_out, mask, msk_real, msk_scp,
                  CFilter.msk_filter_in, hmem, msk_true, bool_decide_False]
          | Yield tid =>
              rfl
          | GetTid =>
              rfl
      | inr1 rest =>
          cases rest with
          | inl1 pg =>
              rfl
          | inr1 core =>
              cases core <;> simp [CFilter.msk_filter_out, mask, msk_real]

def initial_st (genv : GEnv.t.{g+1}) : initMap.{g+1} :=
  PartialMap.singleton v_mem (some ((Mem.load_mem.{g+1} genv)↑))

@[rocq_alias MemI.smod]
def smod (genv : GEnv.t.{g+1}) : SMod.t.{g+1} «Σ» :=
  { scopes := scopes
    fnsems := fnsems («Σ» := «Σ»)
    initial_st := initial_st genv
    sorted_scopes := by
      unfold scopes
      prove_nodup
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      cases hlookup : PartialMap.get? (fnsems («Σ» := «Σ»)) fno with
      | none =>
          simp [hlookup] at hx
      | some opt =>
          cases opt with
          | none =>
              simp [hlookup] at hx
          | some y =>
              simp [hlookup] at hx
              subst x
              have hmask := fnsems_lookup_mask (fno := fno) (x := y) hlookup
              rw [hmask]
              constructor
              · intro k v hmaskEvent
                simp [mask, msk_real, msk_scp, subevent_pg_cris_eq] at hmaskEvent
                exact of_decide_eq_true hmaskEvent
              · intro k hmaskEvent
                simp [mask, msk_real, msk_scp, subevent_pg_cris_eq] at hmaskEvent
                exact of_decide_eq_true hmaskEvent
    well_scoped_init := by
      intro k hk
      change (PartialMap.get? (initial_st genv) k).isSome = true at hk
      unfold initial_st at hk
      cases hlookup : PartialMap.get?
          (PartialMap.singleton v_mem (some ((Mem.load_mem.{g+1} genv)↑)) : initMap.{g+1}) k with
      | none => simp [hlookup] at hk
      | some v =>
          rw [Iris.Std.lookup_singleton_Some] at hlookup
          rcases hlookup with ⟨hkEq, _⟩
          subst k
          simp [v_mem, scopes, sf]
    nodup_init := by
      intro _ k v hv
      unfold initial_st at hv
      rw [Iris.Std.lookup_singleton_Some] at hv
      rcases hv with ⟨_, hv⟩
      subst v
      rfl }

@[rocq_alias MemI.t]
def t (genv : GEnv.t.{g+1}) : Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) ∅
    (smod («Σ» := «Σ») genv)

@[rocq_alias MemI.filter_prophecy]
theorem filter_prophecy (mn : String) (genv : GEnv.t.{g+1}) :
    CFilter.filter (Prophecy.exports mn)
      (t (Γ := Γ) (α := α) (β := β) (τ := τ) genv) =
    t (Γ := Γ) (α := α) (β := β) (τ := τ) genv := by
  apply Mod.t_eq
  · rfl
  · apply Std.ExtTreeMap.ext_getElem?_iff.mpr
    intro fno
    unfold CFilter.filter t SMod.to_mod Mod.fnsems SMod.fnsems smod
    simp only [Std.ExtTreeMap.getElem?_map]
    cases hfn : (fnsems («Σ» := «Σ»))[fno]? with
    | none =>
        simp
    | some opt =>
        cases opt with
        | none =>
            simp
        | some x =>
            have hmask := fnsems_lookup_mask (fno := fno) (x := x) hfn
            cases x with
            | mk msk bd =>
                simp [SMod.fnsem_to_mod, CFilter.filter_fnsem]
                have hmask' : msk = mask («Σ» := «Σ») := by
                  simpa using hmask
                rw [hmask']
                exact msk_filter_out_prophecy_mask («Σ» := «Σ») mn
  · rfl

@[rocq_alias MemI.filter_helping]
theorem filter_helping (mn : String) (genv : GEnv.t.{g+1}) :
    CFilter.filter (Helping.exports mn)
      (t (Γ := Γ) (α := α) (β := β) (τ := τ) genv) =
    t (Γ := Γ) (α := α) (β := β) (τ := τ) genv := by
  apply Mod.t_eq
  · rfl
  · apply Std.ExtTreeMap.ext_getElem?_iff.mpr
    intro fno
    unfold CFilter.filter t SMod.to_mod Mod.fnsems SMod.fnsems smod
    simp only [Std.ExtTreeMap.getElem?_map]
    cases hfn : (fnsems («Σ» := «Σ»))[fno]? with
    | none =>
        simp
    | some opt =>
        cases opt with
        | none =>
            simp
        | some x =>
            have hmask := fnsems_lookup_mask (fno := fno) (x := x) hfn
            cases x with
            | mk msk bd =>
                simp [SMod.fnsem_to_mod, CFilter.filter_fnsem]
                have hmask' : msk = mask («Σ» := «Σ») := by
                  simpa using hmask
                rw [hmask']
                exact msk_filter_out_helping_mask («Σ» := «Σ») mn
  · rfl

@[rocq_alias MemI.real]
theorem real (genv : GEnv.t.{g+1}) :
    real_mod (t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) genv) := by
  intro fno x hx
  have hreal :
      (∀ P : iProp «Σ»,
        (mask («Σ» := «Σ»)) EventUnit.{g+1}
          (subevent (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ»)
            EventUnit.{g+1} (agE.Assume P)) = false) ∧
        ∀ X : Type (g + 2),
          (mask («Σ» := «Σ»)) X
              (subevent (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X (coreE.Take X)) = true →
            ∃ P : Prop, X = EventProp.{g+1} P := by
    constructor
    · intro P
      rfl
    · intro X htake
      letI : Decidable (∃ P : Prop, X = EventProp.{g+1} P) :=
        Classical.propDecidable _
      simp [mask, msk_real] at htake
      exact of_decide_eq_true htake
  unfold t SMod.to_mod Mod.fnsems at hx
  simp only [PartialMap.get?, Std.ExtTreeMap.getElem?_map] at hx
  cases h : (SMod.fnsems (smod («Σ» := «Σ») genv))[fno]? with
  | none =>
      simp [h] at hx
  | some opt =>
      cases opt with
      | none =>
          simp [h] at hx
          subst x
          trivial
      | some kb =>
          cases kb with
          | mk msk0 bd =>
              simp [h, SMod.fnsem_to_mod] at hx
              subst x
              change
                PartialMap.get? (fnsems («Σ» := «Σ»)) fno =
                  some (some (msk0, bd)) at h
              have hmask := fnsems_lookup_mask (fno := fno) (x := (msk0, bd)) h
              have hmask' : msk0 = mask («Σ» := «Σ») := by
                simpa using hmask
              rw [hmask']
              exact hreal

end MemI

end

end CRIS
