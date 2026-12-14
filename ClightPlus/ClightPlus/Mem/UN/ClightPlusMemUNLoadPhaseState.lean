module
public import ClightPlus.Mem.UN.ClightPlusMemUNState

@[expose] public section
namespace ClightPlus.ClightPlusMemUNproof_load
open CRIS Iris BI Iris.Std Iris.Discrete Iris.Discrete.CMRA
noncomputable section
set_option autoImplicit false
variable {«Σ» : GRA.{1}} [clightmemGS «Σ»]

/-- Native load ownership with an arbitrary LINEAR retained phase. The phase
may depend on the same state and exact concrete/logical witnesses. -/
def LoadStateWith (Phase : stateGS «Σ» → Mem.mem → memUR → iProp «Σ»)
    (STATE : stateGS «Σ») (mem_tgt : Mem.mem) (mem_src : memUR) : iProp «Σ» :=
  letI := STATE
  iprop((MemI.v_mem ↦src (Any.upcast mem_tgt : Any.t.{0})) ∗
    (MemI.v_mem ↦tgt (Any.upcast mem_tgt : Any.t.{0})) ∗
    ⌜sim_mem mem_src mem_tgt⌝ ∗
    own (clightmemGS.clightmem_name «Σ») (ULift.up mem_src : ClightMemRA) ∗
    Phase STATE mem_tgt mem_src)

/-- The exact old phase, for compatibility only. The original LoadState
DECLARATION/BODY remains in ClightPlusMemUNState without any edits. -/
def legacyPhase (genv : GEnv.t.{0}) : stateGS «Σ» → Mem.mem → memUR → iProp «Σ» :=
  fun _ _ _ => iprop((uninit ((1 : Iris.Std.Qp) / 2) ∗
    genv_permissions_uncaptured genv genv Pos.P1 ∗
    (Vnullptr ≃[m_null] Vnullptr)) ∨ init)

theorem legacy_state (genv : GEnv.t.{0}) :
    LoadState («Σ» := «Σ») genv = LoadStateWith (legacyPhase genv) := rfl

end
end ClightPlus.ClightPlusMemUNproof_load
