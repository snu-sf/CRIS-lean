module

public import ClightPlus.Mem.ClightPlusMemA

@[expose] public section

namespace ClightPlus.MemA

open CRIS Iris BI Iris.Std

noncomputable section

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

/-! A `free` contract that also covers the C-defined `free(NULL)` case.

The original `free_spec` intentionally describes complete dynamic objects.
This additive contract keeps that branch and adds the null branch, where the
memory operation leaves the heap unchanged and returns `Vundef`. -/
def free_nullable_spec : fspec.{0} «Σ» :=
  fspec_simple (X := Unit) (fun _ =>
    ((fun varg => iprop(
      ⌜varg = (([Vnullptr] : List val)↑ : Any.t.{0})⌝ ∨
      (∃ m : metadata, ∃ mvs : List memval, ∃ vaddr : val,
        ⌜varg = (([vaddr] : List val)↑ : Any.t.{0}) ∧
          _root_.Int.ofNat mvs.length = m.sz⌝ ∗
        points_to vaddr m mvs 1 ∗
        is_alive m Dynamic 1 vaddr))),
     (fun vret => iprop(⌜vret = (Vundef↑ : Any.t.{0})⌝))))

/-- A nullable provider also supplies the original whole-allocation contract. -/
theorem free_nullable_implies_free :
    ⊢@{iProp «Σ»} fspec_imply
      (fspec_to_rel free_nullable_spec) (fspec_to_rel free_spec) := by
  unfold fspec_imply
  iintro %P %Q %Hrel %varg %arg PRE
  rcases Hrel with ⟨u, rfl, rfl⟩
  iapply own_bupd_intro
  iexists free_nullable_spec.precond ()
  iexists free_nullable_spec.postcond ()
  isplit
  · ipure_intro
    exact ⟨(), rfl, rfl⟩
  · isplitl [PRE]
    · iunfold free_spec, fspec_simple, fspec_mk in PRE
      icases PRE with ⟨%EQ, PRE⟩
      iunfold free_nullable_spec, fspec_simple, fspec_mk
      isplitl []
      · ipure_intro
        exact EQ
      · iright
        iexact PRE
    · iintro %vret %ret POST
      iapply own_bupd_intro
      iunfold free_nullable_spec, fspec_simple, fspec_mk in POST
      iunfold free_spec, fspec_simple, fspec_mk
      iexact POST

end
end ClightPlus.MemA
