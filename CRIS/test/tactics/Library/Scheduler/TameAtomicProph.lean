module

import CRIS.Library.Scheduler.TameAtomicProph

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

universe u rs rt

variable {Γ : HRA.{u+2}} {«Σ» : GRA.{u+2}} {α : GAT.t.{u+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{u+2}}
variable {X : Type (u+2)} {Obs : Type u}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [prophGS «Σ»] [Inhabited Obs]
variable [stateGS «Σ»] [schGS Γ «Σ» α]
variable {R_s : Type rs} {R_t : Type rt}

-- The registered head must leave the accessor at index zero, with the
-- final yield retained in the commit continuation.
example
    (mn : String) (sp_proph : specmap.{u+1} «Σ») (id : Prophecy.ID.{u})
    (obs : Any.t.{u+1} → Obs)
    (P Q : X → Any.t.{u+1} → iProp «Σ») (arg : Any.t.{u+1})
    (fls flt : GMap fname (fbody.{u+1} «Σ»))
    (Ist : iProp «Σ») (E : CoPset)
    (g : isim_rel.{u+1,rs,rt} «Σ»)
    (RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t) (ps pt : Bool)
    (ktr_s : Unit → itree (crisE.{u+1} «Σ») R_s)
    (ktr_t : Any.t.{u+1} → itree (crisE.{u+1} «Σ») R_t)
    (msk_s : emask.{u+1} «Σ») (sp_s sp_t : specmap.{u+1} «Σ»)
    (HyS : PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
    (HyT : PartialMap.get? sp_t.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
    (HyProphT : PartialMap.get? sp_t.1
      (fname.funid (fn_name (Prophecy.resolve.{u} mn))) = none)
    (Hresolve : PartialMap.get? flt (fname.funid (fn_name (Prophecy.resolve.{u} mn))) =
      some (SB.sandbox_body
        (ProphecyA.mask («Σ» := «Σ»),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_proph
            (fsp_some (ProphecyA.resolve_spec («Σ» := «Σ»)), fbody_trivial))))
    (Hacc : ⊢@{iProp «Σ»}
      atomicAccSimple (Γ := Γ) (α := α) (β := β)
        0 E E ∅ Ist
        (fun xstr : X × stream Obs => iprop(P xstr.1 arg ∗ stream_proph id xstr.2))
        iprop(emp)
        (fun xstr ret => iprop(
          Q xstr.1 ret ∗ ⌜shead xstr.2 = obs ret⌝ ∗ stream_proph id (stail xstr.2)))
        (fun _ ret =>
          wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E, E) g R_s R_t RR true true
            (SB.sandbox msk_s
              (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                (Sch.yield (E := crisE.{u+1} «Σ»))) >>= ktr_s)
            (SB.sandbox msk_true
              (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
                (Sch.yield (E := crisE.{u+1} «Σ»))) >>=
              (fun _ => SB.sandbox msk_true
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t (Ret ret)) >>= ktr_t)))) :
    Ist ⊢
    wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E, E) g R_s R_t RR ps pt
      (SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (Sch.yield (E := crisE.{u+1} «Σ»))) >>= ktr_s)
      (SB.sandbox msk_true
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
          (tame_update_proph mn id obs P Q arg)) >>= ktr_t) := by
  iintro IST
  tForceT
  iapply Hacc

-- Unsupported head, strict mode rejects it. The optional update has its own
-- simulation rule, but deliberately does not opt into automatic dispatch.
example : True := by
  fail_if_success tForceTProphUpdate true CRIS.tame_update_proph_opt
  trivial

-- Unsupported head, non-strict mode leaves the original goal in place.
set_option linter.unusedTactic false in
example : True := by
  tForceTProphUpdate false CRIS.tame_update_proph_opt
  trivial

-- Once the head matches, a failure applying its rule cannot fall back to
-- the non-strict no-op branch, even for an unsupported simulation goal.
example : True := by
  fail_if_success tForceTProphUpdate false CRIS.tame_update_proph
  trivial

end CRIS
