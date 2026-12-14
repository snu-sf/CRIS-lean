module
public import ClightPlus.Mem.UN.ClightPlusMemUNproofHeader

@[expose] public section
namespace ClightPlus
open CRIS Iris BI Iris.Discrete Iris.Discrete.CMRA Iris.Std
noncomputable section
namespace ClightPlusMemUNproof_load
variable {«Σ» : GRA.{1}} [clightmemGS «Σ»]
variable (genv : GEnv.t.{0})

/-- Native memory ownership with its actual logical and concrete memory witnesses. -/
def LoadState (STATE : stateGS «Σ») (mem_tgt : Mem.mem) (mem_src : memUR) : iProp «Σ» :=
  letI := STATE
  iprop((MemI.v_mem ↦src (Any.upcast mem_tgt : Any.t.{0})) ∗
    (MemI.v_mem ↦tgt (Any.upcast mem_tgt : Any.t.{0})) ∗
    ⌜sim_mem mem_src mem_tgt⌝ ∗
    own (clightmemGS.clightmem_name «Σ») (ULift.up mem_src : ClightMemRA) ∗
    ((uninit ((1 : Iris.Std.Qp) / 2) ∗
      genv_permissions_uncaptured genv genv Pos.P1 ∗
      (Vnullptr ≃[m_null] Vnullptr)) ∨ init))

end ClightPlusMemUNproof_load
end
end ClightPlus
