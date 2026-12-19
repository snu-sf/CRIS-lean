/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Scheduler.TameAtomicRules
public import CRIS.Library.Prophecy.ProphecyStream
public import CRIS.IrisSystem.Atomic
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Tamed atomic updates with stream prophecies

Lean port of `library/scheduler/TameAtomicProph.v`.

* `stream_proph_resolve_open`, `cInlineT` and the closing wand use the existing
  `wsim_stream_proph_resolve` rule for that exact sequence.
* `tApplyTameUpdateProph` applies `tame_update_proph_tgt_rr_au`. The first
  three side conditions use `simpl_sp`. For the fourth condition,
  `prove_inline_cond`, `simpl_map`, `prove_sb_cond`, and `ss` use
  `prove_inline_cond`, `_cStart_simpl_map`, `prove_sb_cond`, and
  `assumption` or `rfl` respectively. The final four mask obligations
  use `solve_msk`.
* `iFrame`, `iExists`, `iAuIntro`, and `rewrite atomic_acc_equiv_simple`
  become `iframe`, `iexists`, `iAuIntro`, and the accessor equivalence.
* `tForceTProphUpdate strict hd ::=` extends the same syntax via `elab_rules`.
  The outer dispatcher has already extracted the head from the target Expr.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

noncomputable section

universe u rs rt

variable {Γ : HRA.{u+2}} {«Σ» : GRA.{u+2}} {α : GAT.t.{u+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{u+2}}

variable {X : Type (u+2)} {Obs : Type u}

@[rocq_alias tame_update_proph]
def tame_update_proph
    (mn : String) (id : Prophecy.ID.{u}) (obs : Any.t.{u+1} → Obs)
    (P Q : X → Any.t.{u+1} → iProp «Σ») : fbody.{u+1} «Σ» :=
  fun arg => yield_iter (E := crisE.{u+1} «Σ») (fun arg =>
    abt <- trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
      (ULift.{u+2,0} Bool) (coreE.Choose (ULift.{u+2,0} Bool)) ;;
    res <- trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
      (GRAUR «Σ») (coreE.Choose (GRAUR «Σ»)) ;;
    if abt.down then
      trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
        (agE.Guarantee (iprop(∀ x, P x arg -∗ |==> (Own res ∗ P x arg)) : iProp «Σ»)) ;;;
      trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
        (agE.AssumeRes res) ;;;
      Ret (E := crisE.{u+1} «Σ») (R := Any.t.{u+1} ⊕ Any.t.{u+1}) (Sum.inl arg)
    else
      ret <- trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
        Any.t.{u+1} (coreE.Choose Any.t.{u+1}) ;;
      trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
        (agE.Guarantee (iprop(∀ x, P x arg -∗ |==> (Own res ∗ Q x ret)) : iProp «Σ»)) ;;;
      trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
        (agE.AssumeRes res) ;;;
      _resolved <- trigger (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
        (callE.Call (fn_name (Prophecy.resolve.{u} mn))
          ((((id, ((obs ret)↑↑)) : Prophecy.ID.{u} × SAny.t.{u})↑) : Any.t.{u+1})) ;;
      Ret (E := crisE.{u+1} «Σ») (R := Any.t.{u+1} ⊕ Any.t.{u+1}) (Sum.inr ret)
  ) arg

-- The target dispatcher checks this head after cNormT.
attribute [irreducible] tame_update_proph

@[rocq_alias tame_update_proph_opt]
def tame_update_proph_opt
    (mn : String) (id : Prophecy.ID.{u}) (obs : Any.t.{u+1} → Option Obs)
    (P Q : X → Any.t.{u+1} → iProp «Σ») : fbody.{u+1} «Σ» :=
  fun arg => yield_iter (E := crisE.{u+1} «Σ») (fun arg =>
    abt <- trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
      (ULift.{u+2,0} Bool) (coreE.Choose (ULift.{u+2,0} Bool)) ;;
    res <- trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
      (GRAUR «Σ») (coreE.Choose (GRAUR «Σ»)) ;;
    if abt.down then
      trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
        (agE.Guarantee (iprop(∀ x, P x arg -∗ |==> (Own res ∗ P x arg)) : iProp «Σ»)) ;;;
      trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
        (agE.AssumeRes res) ;;;
      Ret (E := crisE.{u+1} «Σ») (R := Any.t.{u+1} ⊕ Any.t.{u+1}) (Sum.inl arg)
    else
      ret <- trigger (E := coreE.{u+1}) (F := crisE.{u+1} «Σ»)
        Any.t.{u+1} (coreE.Choose Any.t.{u+1}) ;;
      trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
        (agE.Guarantee (iprop(∀ x, P x arg -∗ |==> (Own res ∗ Q x ret)) : iProp «Σ»)) ;;;
      trigger (E := agE.{u+1} «Σ») (F := crisE.{u+1} «Σ») EventUnit.{u+1}
        (agE.AssumeRes res) ;;;
      (match obs ret with
      | some observed =>
        _resolved <- trigger (E := callE.{u+1}) (F := crisE.{u+1} «Σ») Any.t.{u+1}
          (callE.Call (fn_name (Prophecy.resolve.{u} mn))
            ((((id, (observed↑↑)) : Prophecy.ID.{u} × SAny.t.{u})↑) : Any.t.{u+1})) ;;
        Ret (E := crisE.{u+1} «Σ») ()
      | none => Ret (E := crisE.{u+1} «Σ») ()) ;;;
      Ret (E := crisE.{u+1} «Σ») (R := Any.t.{u+1} ⊕ Any.t.{u+1}) (Sum.inr ret)
  ) arg

variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [prophGS «Σ»] [Inhabited Obs]

@[rocq_alias tame_proph_opt_pre]
def tame_proph_opt_pre (id : Prophecy.ID.{u}) (obs : Any.t.{u+1} → Option Obs)
    (Q : X → Any.t.{u+1} → iProp «Σ») (x : X)
    (state : Option (stream Obs)) : iProp «Σ» :=
  match state with
  | some str => stream_proph id str
  | none => iprop(□ (∀ ret, Q x ret -∗ Q x ret ∗ ⌜obs ret = none⌝))

@[rocq_alias tame_proph_opt_post]
def tame_proph_opt_post (id : Prophecy.ID.{u}) (obs : Any.t.{u+1} → Option Obs)
    (state : Option (stream Obs)) (ret : Any.t.{u+1}) : iProp «Σ» :=
  match state with
  | some str =>
    match obs ret with
    | some observed => iprop(⌜shead str = observed⌝ ∗ stream_proph id (stail str))
    | none => stream_proph id str
  | none => iprop(⌜obs ret = none⌝)

variable [stateGS «Σ»] [schGS Γ «Σ» α]
variable {R_s : Type rs} {R_t : Type rt}

attribute [local instance_reducible] Sch.yieldArg

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 1800000 in
@[rocq_alias tame_update_proph_opt_tgt_rr_au]
theorem tame_update_proph_opt_tgt_rr_au
    (mn : String) (sp_proph : specmap.{u+1} «Σ») (id : Prophecy.ID.{u})
    (obs : Any.t.{u+1} → Option Obs)
    (P Q : X → Any.t.{u+1} → iProp «Σ») (R : iProp «Σ») (arg : Any.t.{u+1})
    (fls flt : GMap fname (fbody.{u+1} «Σ»))
    (Ist : iProp «Σ») (E : CoPset)
    (g : isim_rel.{u+1,rs,rt} «Σ»)
    (RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t) (ps pt : Bool)
    (ktr_s : Unit → itree (crisE.{u+1} «Σ») R_s)
    (ktr_t : Any.t.{u+1} → itree (crisE.{u+1} «Σ») R_t)
    (msk_s msk_t : emask.{u+1} «Σ») (sp_s sp_t : specmap.{u+1} «Σ»)
    (HyS : PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
    (HyT : PartialMap.get? sp_t.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
    (HyProphT : PartialMap.get? sp_t.1
      (fname.funid (fn_name (Prophecy.resolve.{u} mn))) = none)
    (Hresolve : PartialMap.get? flt (fname.funid (fn_name (Prophecy.resolve.{u} mn))) =
      some (SB.sandbox_body
        (ProphecyA.mask («Σ» := «Σ»),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_proph
            (fsp_some (ProphecyA.resolve_spec («Σ» := «Σ»)), fbody_trivial))))
    (Hmsk : tame_update_msk msk_t)
    (Hresolve_msk : img_msk (ProphecyA.mask («Σ» := «Σ»)))
    (HyTcall : msk_t _ (subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ»)
      Any.t.{u+1} (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg)) = true)
    (HprophCall : ∀ ret observed, obs ret = some observed →
      msk_t _ (subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ»)
      Any.t.{u+1} (callE.Call (fn_name (Prophecy.resolve.{u} mn))
        ((((id, (observed↑↑)) : Prophecy.ID.{u} × SAny.t.{u})↑) : Any.t.{u+1}))) = true) :
    iprop(Ist ∗ R ∗
      (∃ n : Nat,
        atomicUpdate (Γ := Γ) (α := α) (β := β)
          n E E ∅ (fun _ : EventUnit.{u+1} => iprop(Ist ∗ R))
          (fun xstr : X × Option (stream Obs) => iprop(
            P xstr.1 arg ∗ tame_proph_opt_pre id obs Q xstr.1 xstr.2))
          (fun xstr ret => iprop(
            Q xstr.1 ret ∗ tame_proph_opt_post id obs xstr.2 ret))
          (fun _ _ => iprop(emp))
          (fun _ _ _ ret =>
            wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E, E) g R_s R_t RR true true
              (SB.sandbox msk_s
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                  (Sch.yield (E := crisE.{u+1} «Σ»))) >>= ktr_s)
              (SB.sandbox msk_t
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
                  (Sch.yield (E := crisE.{u+1} «Σ»))) >>=
                (fun _ => SB.sandbox msk_t
                  (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t (Ret ret)) >>= ktr_t))))) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E, E) g R_s R_t RR ps pt
      (SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (Sch.yield (E := crisE.{u+1} «Σ»))) >>= ktr_s)
      (SB.sandbox msk_t
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
          (tame_update_proph_opt mn id obs P Q arg)) >>= ktr_t) := by
  iintro ⟨IST, HR, %n, HAU⟩
  rcases Hmsk with ⟨_Hchoose, _HassumeRes, _Hguarantee⟩
  unfold tame_update_proph_opt
  iapply wsim_reset
  cCoind CIH g' Hg with (n)
  istart
  iintro ⟨⟨IST, HR⟩, HAU⟩
  rw [unfold_yield_iter]
  cNormT
  iapply (wsim_yield_tgt_rr E g' ktr_s _ msk_s msk_t sp_s sp_t HyS HyT HyTcall)
  isplitl [IST]
  · iexact IST
  iintro IST
  cNormT
  iapply wsim_choose_tgt
  iintro %abt
  cNormT
  iapply wsim_choose_tgt
  iintro %res
  ihave Hacc := aupd_aacc $$ HAU
  iunfold atomicAcc in Hacc
  imod Hacc with HAU
  imod HAU $$ %PUnit.unit [IST HR] with ⟨%xstr, ⟨HP, Hproph⟩, HAU⟩
  · isplitl [IST]
    · iexact IST
    · iexact HR
  rcases xstr with ⟨x, state⟩
  rcases abt with ⟨_ | _⟩
  · cNormT
    iapply wsim_choose_tgt
    iintro %ret
    cNormT
    iapply wsim_guarantee_tgt
    iintro GRT
    ihave Hcommit := BI.and_elim_r $$ HAU
    imod GRT $$ %x HP with ⟨Hres, HQ⟩
    cNormT
    iapply wsim_assume_res_tgt
    isplitl [Hres]
    · iexact Hres
    cases state with
    | some str =>
      iunfold tame_proph_opt_pre in Hproph
      cases Hobs : obs ret with
      | some observed =>
        cNormT
        rw [HyProphT]
        iapply wsim_tau_tgt
        cNormT
        rw [HprophCall ret observed Hobs]
        simp only [← itreeS.bind_trigger, itreeS.bind_bind]
        iapply (wsim_stream_proph_resolve fls flt Ist R_s R_t RR true true
          mn sp_proph id str observed _ _ E ∅ g' Hresolve Hresolve_msk) $$ Hproph
        iintro Hhead Htail
        imod Hcommit $$ %ret [HQ Hhead Htail] with ⟨%_ret_s, _, Hpost⟩
        · isplitl [HQ]
          · iexact HQ
          simp only [tame_proph_opt_post, Hobs]
          isplitl [Hhead]
          · iexact Hhead
          · iexact Htail
        imod Hpost
        cNormT
        iapply (wsim_mono_knowledge (g0 := g))
        · intro Rs Rt RR ps pt i_s i_t
          iintro H
          imodintro
          iapply Hg
          iexact H
        · iexact Hpost
      | none =>
        cNormT
        imod Hcommit $$ %ret [HQ Hproph] with ⟨%_ret_s, _, Hpost⟩
        · isplitl [HQ]
          · iexact HQ
          simp only [tame_proph_opt_post, Hobs]
          iexact Hproph
        imod Hpost
        iapply (wsim_mono_knowledge (g0 := g))
        · intro Rs Rt RR ps pt i_s i_t
          iintro H
          imodintro
          iapply Hg
          iexact H
        · iexact Hpost
    | none =>
      iunfold tame_proph_opt_pre in Hproph
      ihave ⟨HQ, %Hobs⟩ := Hproph $$ %ret HQ
      rw [Hobs]
      cNormT
      imod Hcommit $$ %ret [HQ] with ⟨%_ret_s, _, Hpost⟩
      · isplitl [HQ]
        · iexact HQ
        simp only [tame_proph_opt_post]
        ipure_intro
        exact Hobs
      imod Hpost
      iapply (wsim_mono_knowledge (g0 := g))
      · intro Rs Rt RR ps pt i_s i_t
        iintro H
        imodintro
        iapply Hg
        iexact H
      · iexact Hpost
  · cNormT
    iapply wsim_guarantee_tgt
    iintro GRT
    ihave Habort := BI.and_elim_l $$ HAU
    imod GRT $$ %x HP with ⟨Hres, HP⟩
    cNormT
    iapply wsim_assume_res_tgt
    isplitl [Hres]
    · iexact Hres
    cNormT
    iapply wsim_tau_tgt
    imod Habort $$ [HP Hproph] with ⟨⟨IST, HR⟩, HAU⟩
    · isplitl [HP]
      · iexact HP
      · iexact Hproph
    simp only [← itreeS.bind_trigger]
    iapply wsim_progress
    iintro WINV
    iapply (CIH n)
    iframe

set_option maxHeartbeats 1800000 in
@[rocq_alias tame_update_proph_tgt_au]
theorem tame_update_proph_tgt_au
    (mn : String) (sp_proph : specmap.{u+1} «Σ») (id : Prophecy.ID.{u}) (str : stream Obs)
    (obs : Any.t.{u+1} → Obs)
    (P Q : X → Any.t.{u+1} → iProp «Σ») (arg : Any.t.{u+1})
    (fls flt : GMap fname (fbody.{u+1} «Σ»))
    (Ist : iProp «Σ») (E : CoPset)
    (g : isim_rel.{u+1,rs,rt} «Σ»)
    (RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t) (ps pt : Bool)
    (mtid stid : Nat)
    (ktr_s : Unit → itree (crisE.{u+1} «Σ») R_s)
    (ktr_t : Any.t.{u+1} → itree (crisE.{u+1} «Σ») R_t)
    (msk_s msk_t : emask.{u+1} «Σ») (sp_s sp_t : specmap.{u+1} «Σ»)
    (HyS : PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.yield.{u})) =
      fsp_some (fspec_to_rel (SchA.yield_spec (Γ := Γ) (α := α) (β := β) (τ := τ) E)))
    (HyT : PartialMap.get? sp_t.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
    (HyProphT : PartialMap.get? sp_t.1
      (fname.funid (fn_name (Prophecy.resolve.{u} mn))) = none)
    (Hresolve : PartialMap.get? flt (fname.funid (fn_name (Prophecy.resolve.{u} mn))) =
      some (SB.sandbox_body
        (ProphecyA.mask («Σ» := «Σ»),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_proph
            (fsp_some (ProphecyA.resolve_spec («Σ» := «Σ»)), fbody_trivial))))
    (Hmsk : tame_update_msk msk_t)
    (Hresolve_msk : img_msk (ProphecyA.mask («Σ» := «Σ»)))
    (HyTcall : msk_t _ (subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ»)
      Any.t.{u+1} (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg)) = true)
    (HprophCall : ∀ ret, msk_t _ (subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ»)
      Any.t.{u+1} (callE.Call (fn_name (Prophecy.resolve.{u} mn))
        ((((id, ((obs ret)↑↑)) : Prophecy.ID.{u} × SAny.t.{u})↑) : Any.t.{u+1}))) = true) :
    iprop(Ist ∗
      SchA.Tid (Γ := Γ) (α := α) (β := β) (τ := τ) mtid stid ∗
      (∃ n : Nat,
        atomicUpdate (Γ := Γ) (α := α) (β := β)
          n E E ∅ (fun _ : EventUnit.{u+1} => iprop(emp))
          (fun x => iprop(P x arg ∗ stream_proph id str))
          (fun x ret => iprop(Q x ret ∗ ⌜shead str = obs ret⌝ ∗ stream_proph id (stail str)))
          (fun _ _ => iprop(emp))
          (fun _ _ _ ret => iprop(
            Ist -∗
            SchA.Tid (Γ := Γ) (α := α) (β := β) (τ := τ) mtid stid -∗
            wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E, E) g R_s R_t RR true true
              (SB.sandbox msk_s
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                  (Sch.yield (E := crisE.{u+1} «Σ»))) >>= ktr_s)
              (ktr_t ret))))) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E, E) g R_s R_t RR ps pt
      (SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (Sch.yield (E := crisE.{u+1} «Σ»))) >>= ktr_s)
      (SB.sandbox msk_t
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
          (tame_update_proph mn id obs P Q arg)) >>= ktr_t) := by
  iintro ⟨IST, HTid, %n, HAU⟩
  rcases Hmsk with ⟨_Hchoose, _HassumeRes, _Hguarantee⟩
  unfold tame_update_proph
  iapply wsim_reset
  cCoind CIH g' Hg with (n)
  istart
  iintro ⟨⟨IST, HTid⟩, HAU⟩
  rw [unfold_yield_iter]
  cNormT
  iapply (wsim_yield_tgt_ir E g' ktr_s _ msk_s msk_t sp_s sp_t mtid stid HyS HyT HyTcall)
  isplitl [IST]
  · iexact IST
  isplitl [HTid]
  · iexact HTid
  iintro IST HTid
  cNormT
  iapply wsim_choose_tgt
  iintro %abt
  cNormT
  iapply wsim_choose_tgt
  iintro %res
  ihave Hacc := aupd_aacc $$ HAU
  iunfold atomicAcc in Hacc
  imod Hacc with HAU
  imod HAU $$ %PUnit.unit [] with ⟨%x, ⟨HP, Hproph⟩, HAU⟩
  · iemp_intro
  rcases abt with ⟨_ | _⟩
  · cNormT
    iapply wsim_choose_tgt
    iintro %ret
    cNormT
    iapply wsim_guarantee_tgt
    iintro GRT
    ihave Hcommit := BI.and_elim_r $$ HAU
    imod GRT $$ %x HP with ⟨Hres, HQ⟩
    cNormT
    iapply wsim_assume_res_tgt
    isplitl [Hres]
    · iexact Hres
    cNormT
    rw [HyProphT]
    iapply wsim_tau_tgt
    cNormT
    rw [HprophCall ret]
    simp only [← itreeS.bind_trigger, itreeS.bind_bind]
    iapply (wsim_stream_proph_resolve fls flt Ist R_s R_t RR true true
      mn sp_proph id str (obs ret) _ _ E ∅ g' Hresolve Hresolve_msk) $$ Hproph
    iintro Hhead Htail
    imod Hcommit $$ %ret [HQ Hhead Htail] with ⟨%_ret_s, _, Hpost⟩
    · isplitl [HQ]
      · iexact HQ
      isplitl [Hhead]
      · iexact Hhead
      · iexact Htail
    imod Hpost
    rw [SRed.bind, SBRed.bind, itreeS.bind_bind]
    iapply (wsim_yield_tgt_ir E g' ktr_s _ msk_s msk_t sp_s sp_t mtid stid HyS HyT HyTcall)
    isplitl [IST]
    · iexact IST
    isplitl [HTid]
    · iexact HTid
    iintro IST HTid
    rw [SRed.ret, SBRed.ret, itreeS.bind_ret_l]
    iapply (wsim_mono_knowledge (g0 := g))
    · intro Rs Rt RR ps pt i_s i_t
      iintro H
      imodintro
      iapply Hg
      iexact H
    · iapply Hpost $$ IST HTid
  · cNormT
    iapply wsim_guarantee_tgt
    iintro GRT
    ihave Habort := BI.and_elim_l $$ HAU
    imod GRT $$ %x HP with ⟨Hres, HP⟩
    cNormT
    iapply wsim_assume_res_tgt
    isplitl [Hres]
    · iexact Hres
    cNormT
    iapply wsim_tau_tgt
    imod Habort $$ [HP Hproph] with ⟨_, HAU⟩
    · isplitl [HP]
      · iexact HP
      · iexact Hproph
    simp only [← itreeS.bind_trigger]
    iapply wsim_progress
    iintro WINV
    iapply (CIH n)
    iframe

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 1800000 in
@[rocq_alias tame_update_proph_tgt_rr_au]
theorem tame_update_proph_tgt_rr_au
    (mn : String) (sp_proph : specmap.{u+1} «Σ») (id : Prophecy.ID.{u})
    (obs : Any.t.{u+1} → Obs)
    (P Q : X → Any.t.{u+1} → iProp «Σ») (arg : Any.t.{u+1})
    (fls flt : GMap fname (fbody.{u+1} «Σ»))
    (Ist : iProp «Σ») (E : CoPset)
    (g : isim_rel.{u+1,rs,rt} «Σ»)
    (RR : retr_type.{u+1,rs,rt} «Σ» R_s R_t) (ps pt : Bool)
    (ktr_s : Unit → itree (crisE.{u+1} «Σ») R_s)
    (ktr_t : Any.t.{u+1} → itree (crisE.{u+1} «Σ») R_t)
    (msk_s msk_t : emask.{u+1} «Σ») (sp_s sp_t : specmap.{u+1} «Σ»)
    (HyS : PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
    (HyT : PartialMap.get? sp_t.1 (fname.funid (fn_name SchHdr.yield.{u})) = none)
    (HyProphT : PartialMap.get? sp_t.1
      (fname.funid (fn_name (Prophecy.resolve.{u} mn))) = none)
    (Hresolve : PartialMap.get? flt (fname.funid (fn_name (Prophecy.resolve.{u} mn))) =
      some (SB.sandbox_body
        (ProphecyA.mask («Σ» := «Σ»),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_proph
            (fsp_some (ProphecyA.resolve_spec («Σ» := «Σ»)), fbody_trivial))))
    (Hmsk : tame_update_msk msk_t)
    (Hresolve_msk : img_msk (ProphecyA.mask («Σ» := «Σ»)))
    (HyTcall : msk_t _ (subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ»)
      Any.t.{u+1} (callE.Call (fn_name SchHdr.yield.{u}) Sch.yieldArg)) = true)
    (HprophCall : ∀ ret, msk_t _ (subevent (E := callE.{u+1}) (F := crisE.{u+1} «Σ»)
      Any.t.{u+1} (callE.Call (fn_name (Prophecy.resolve.{u} mn))
        ((((id, ((obs ret)↑↑)) : Prophecy.ID.{u} × SAny.t.{u})↑) : Any.t.{u+1}))) = true) :
    iprop(Ist ∗
      (∃ n : Nat,
        atomicUpdate (Γ := Γ) (α := α) (β := β)
          n E E ∅ (fun _ : EventUnit.{u+1} => Ist)
          (fun xstr : X × stream Obs => iprop(P xstr.1 arg ∗ stream_proph id xstr.2))
          (fun xstr ret => iprop(
            Q xstr.1 ret ∗ ⌜shead xstr.2 = obs ret⌝ ∗ stream_proph id (stail xstr.2)))
          (fun _ _ => iprop(emp))
          (fun _ _ _ ret =>
            wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E, E) g R_s R_t RR true true
              (SB.sandbox msk_s
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
                  (Sch.yield (E := crisE.{u+1} «Σ»))) >>= ktr_s)
              (SB.sandbox msk_t
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
                  (Sch.yield (E := crisE.{u+1} «Σ»))) >>=
                (fun _ => SB.sandbox msk_t
                  (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t (Ret ret)) >>= ktr_t))))) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fls flt Ist (E, E) g R_s R_t RR ps pt
      (SB.sandbox msk_s
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
          (Sch.yield (E := crisE.{u+1} «Σ»))) >>= ktr_s)
      (SB.sandbox msk_t
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
          (tame_update_proph mn id obs P Q arg)) >>= ktr_t) := by
  iintro ⟨IST, %n, HAU⟩
  rcases Hmsk with ⟨_Hchoose, _HassumeRes, _Hguarantee⟩
  unfold tame_update_proph
  iapply wsim_reset
  cCoind CIH g' Hg with (n)
  istart
  iintro ⟨IST, HAU⟩
  rw [unfold_yield_iter]
  cNormT
  iapply (wsim_yield_tgt_rr E g' ktr_s _ msk_s msk_t sp_s sp_t HyS HyT HyTcall)
  isplitl [IST]
  · iexact IST
  iintro IST
  cNormT
  iapply wsim_choose_tgt
  iintro %abt
  cNormT
  iapply wsim_choose_tgt
  iintro %res
  ihave Hacc := aupd_aacc $$ HAU
  iunfold atomicAcc in Hacc
  imod Hacc with HAU
  imod HAU $$ %PUnit.unit IST with ⟨%xstr, ⟨HP, Hproph⟩, HAU⟩
  rcases xstr with ⟨x, str⟩
  rcases abt with ⟨_ | _⟩
  · cNormT
    iapply wsim_choose_tgt
    iintro %ret
    cNormT
    iapply wsim_guarantee_tgt
    iintro GRT
    ihave Hcommit := BI.and_elim_r $$ HAU
    imod GRT $$ %x HP with ⟨Hres, HQ⟩
    cNormT
    iapply wsim_assume_res_tgt
    isplitl [Hres]
    · iexact Hres
    cNormT
    rw [HyProphT]
    iapply wsim_tau_tgt
    cNormT
    rw [HprophCall ret]
    simp only [← itreeS.bind_trigger, itreeS.bind_bind]
    iapply (wsim_stream_proph_resolve fls flt Ist R_s R_t RR true true
      mn sp_proph id str (obs ret) _ _ E ∅ g' Hresolve Hresolve_msk) $$ Hproph
    iintro Hhead Htail
    imod Hcommit $$ %ret [HQ Hhead Htail] with ⟨%_ret_s, _, Hpost⟩
    · isplitl [HQ]
      · iexact HQ
      isplitl [Hhead]
      · iexact Hhead
      · iexact Htail
    imod Hpost
    rw [SRed.bind, SBRed.bind, itreeS.bind_bind]
    iapply (wsim_mono_knowledge (g0 := g))
    · intro Rs Rt RR ps pt i_s i_t
      iintro H
      imodintro
      iapply Hg
      iexact H
    · iexact Hpost
  · cNormT
    iapply wsim_guarantee_tgt
    iintro GRT
    ihave Habort := BI.and_elim_l $$ HAU
    imod GRT $$ %x HP with ⟨Hres, HP⟩
    cNormT
    iapply wsim_assume_res_tgt
    isplitl [Hres]
    · iexact Hres
    cNormT
    iapply wsim_tau_tgt
    imod Habort $$ [HP Hproph] with ⟨IST, HAU⟩
    · isplitl [HP]
      · iexact HP
      · iexact Hproph
    simp only [← itreeS.bind_trigger]
    iapply wsim_progress
    iintro WINV
    iapply (CIH n)
    iframe

end

public meta section

open Lean Meta Elab Tactic

/-- Open the atomic update while retaining the target's pending closing yield. -/
def tApplyTameUpdateProph : TacticM Unit := focus do
  evalTactic (← `(tactic|
    (iapply tame_update_proph_tgt_rr_au
     · simpl_sp
       rfl
     · simpl_sp
       rfl
     · simpl_sp
       rfl
     · solve
       | prove_inline_cond
       | _cStart_simpl_map
       | prove_sb_cond
       | first | assumption | rfl
     · solve_msk
     · solve_msk
     · solve_msk
     · intro
       solve_msk
     iframe
     iexists (0 : Nat)
     iAuIntro
     iapply (atomic_acc_equiv_simple _ _ _ _ _ _ _ _ _).mpr)))

-- Commit to the matched prophecy case even in non-strict mode.
@[no_fallback] elab_rules : tactic
  | `(tactic| tForceTProphUpdate $strict:ident $hd:ident) => do
    -- Coq: | @tame_update_proph => tApplyTameUpdateProph
    if hd.getId == ``tame_update_proph then
      tApplyTameUpdateProph
    -- Coq: | _ => lazymatch strict with
    else
      -- Coq: | true => fail 1 "tForceT: target head is not a supported tame update"
      if strict.getId == `true then
        throwError "tForceT: target head is not a supported tame update"
      -- Coq: | false => idtac
      else pure ()

end

end CRIS
