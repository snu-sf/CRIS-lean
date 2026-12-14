module

public import ClightPlus.Mem.ClightPlusMemN
public import ClightPlus.Mem.ClightPlusMemNullable

@[expose] public section

namespace ClightPlus.MemNNullable
open CRIS itreeS Iris BI Iris.Std
noncomputable section

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

/-- The nullable annotation wraps the unchanged concrete N interpreter. -/
def free_entry : fnsem_type.{0} «Σ» :=
  (msk_scp MemN.scopes msk_true,
    (fsp_some (MemA.free_nullable_spec («Σ» := «Σ»)),
      cfunN MemName.free (MemN.free («Σ» := «Σ»))))

def fnsems (genv : GEnv.t.{0}) : fnsemmap.{0} «Σ» :=
  PartialMap.insert (MemN.fnsems genv) (fid MemName.free) (some free_entry)

@[simp] theorem free_lookup (genv : GEnv.t.{0}) :
    PartialMap.get? (fnsems («Σ» := «Σ») genv) (fid MemName.free) =
      some (some free_entry) := by
  exact Iris.Std.lookup_insert

theorem other_lookup (genv : GEnv.t.{0}) (fn : fname)
    (H : fn ≠ (fid MemName.free)) :
    PartialMap.get? (fnsems («Σ» := «Σ») genv) fn =
      PartialMap.get? (MemN.fnsems («Σ» := «Σ») genv) fn := by
  exact Iris.Std.lookup_insert_ne (Ne.symm H)

/-- Every registered operation retains its mask and executable N body. -/
theorem bodies_unchanged (genv : GEnv.t.{0}) (fn : fname) :
    ((PartialMap.get? (fnsems («Σ» := «Σ») genv) fn).bind id).map
        (fun x => (x.1, x.2.2)) =
      ((PartialMap.get? (MemN.fnsems («Σ» := «Σ») genv) fn).bind id).map
        (fun x => (x.1, x.2.2)) := by
  by_cases H : fn = (fid MemName.free)
  · subst fn
    rw [free_lookup]
    unfold MemN.fnsems
    simp (disch := decide) only [fn_name, Iris.Std.LawfulPartialMap.ofList_cons,
      Iris.Std.lookup_insert, Iris.Std.lookup_insert_ne, Option.bind_some]
    rfl
  · rw [other_lookup genv fn H]

/-- Only the annotation for `free` changes. Memory cells, masks, and concrete
operation bodies are inherited from the original N module. -/
def Mod (genv : GEnv.t.{0}) : SMod.t.{0} «Σ» :=
  { MemN.Mod («Σ» := «Σ») genv with
    fnsems := fnsems genv
    well_scoped_fns := by
      intro fn x hx
      by_cases H : fn = (fid MemName.free)
      · subst fn
        rw [lookup_omap_id, free_lookup] at hx
        simp only [Option.bind_some] at hx
        cases hx
        constructor
        · intro k v hk
          exact bool_decide_eq_true_1 _ hk
        · intro k hk
          exact bool_decide_eq_true_1 _ hk
      · apply (MemN.Mod («Σ» := «Σ») genv).well_scoped_fns fn x
        rw [lookup_omap_id] at hx ⊢
        rwa [other_lookup genv fn H] at hx }

def sp (genv : GEnv.t.{0}) : specmap.{0} «Σ» :=
  (PartialMap.insert (MemN.sp («Σ» := «Σ») genv).1 (fid MemName.free)
    (fspec_to_rel (MemA.free_nullable_spec («Σ» := «Σ»))), (MemN.sp («Σ» := «Σ») genv).2)

@[simp] theorem sp_free_lookup (genv : GEnv.t.{0}) :
    PartialMap.get? (sp («Σ» := «Σ») genv).1 (fid MemName.free) =
      fsp_some (MemA.free_nullable_spec («Σ» := «Σ»)) := by
  exact Iris.Std.lookup_insert

theorem sp_other_lookup (genv : GEnv.t.{0}) (fn : fname)
    (H : fn ≠ (fid MemName.free)) :
    PartialMap.get? (sp («Σ» := «Σ») genv).1 fn =
      PartialMap.get? (MemN.sp («Σ» := «Σ») genv).1 fn := by
  exact Iris.Std.lookup_insert_ne (Ne.symm H)

def t (genv : GEnv.t.{0}) (Sp : specmap.{0} «Σ») : CRIS.Mod.t.{0} «Σ» :=
  SMod.to_mod (Γ := Γ) (β := β) Sp (Mod genv)

end
end ClightPlus.MemNNullable
