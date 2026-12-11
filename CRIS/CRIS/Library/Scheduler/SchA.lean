/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Scheduler.SchI
public import CRIS.IrisSystem.Algebra.ULift
public import CRIS.IrisCompat.Algebra.QpFrac
public import CRIS.IrisCompat.Algebra.Lib.GMapView
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Abstract scheduler module

Lean port of the definition surface of `library/scheduler/SchA.v`.
-/

namespace CRIS

open itreeS
open Iris hiding Qp DFrac Agree
open Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

@[rocq_alias SchPost]
abbrev SchPost.{g} (α : GAT.t.{g+2}) : Type (g+2) :=
  SAny.t.{g} → SAny.t.{g} → Sigma (fun n : Nat => GTerm.t α n)

@[rocq_alias joinRA]
abbrev joinRA.{g} (α : GAT.t.{g+2}) : Type (g+2) :=
  GMapView.GMapViewUR Qp Nat (Agree (SchPost.{g} α))

@[rocq_alias newtidRA]
abbrev newtidRA.{g} : Type (g+2) :=
  ULift.{g+2, 0} (GMapView.GMapViewUR Qp Nat (Agree Nat))

@[rocq_alias schGpreS]
class schGpreS.{g} (Γ : HRA.{g+2}) («Σ» : GRA.{g+2}) (α : GAT.t.{g+2})
    [subHG Γ «Σ»] where
  inG_join : inG (joinRA α) «Σ»
  inG_tid : inG newtidRA.{g} «Σ»

attribute [reducible, instance] schGpreS.inG_join schGpreS.inG_tid

@[rocq_alias schGS]
class schGS.{g} (Γ : HRA.{g+2}) («Σ» : GRA.{g+2}) (α : GAT.t.{g+2})
    [subHG Γ «Σ»] extends schGpreS Γ «Σ» α where
  join_name : GName
  tid_name : GName

@[reducible, rocq_alias newschΓ]
noncomputable def newschΓ.{g} : HRA.{g+2} where
  len := 1
  lookup _ := ⟨newtidRA.{g}, inferInstance⟩

@[reducible, rocq_alias «newschΣ»]
noncomputable def «newschΣ».{g} (α : GAT.t.{g+2}) : GRA.{g+2} where
  len := 1
  lookup _ := ⟨joinRA α, inferInstance⟩

@[rocq_alias subG_schGpreS]
instance subG_schGpreS.{g} (Γ : HRA.{g+2}) («Σ» : GRA.{g+2}) (α : GAT.t.{g+2})
    [subHG Γ «Σ»] [subG (newschΓ.{g}).toGRA Γ.toGRA]
    [subG («newschΣ».{g} α) «Σ»] : schGpreS Γ «Σ» α where
  inG_join := inG_ofSubGIndex («Σ₁» := «newschΣ».{g} α) («Σ₂» := «Σ») 0
  inG_tid :=
    let _ : inG newtidRA.{g} Γ.toGRA :=
      inG_ofSubGIndex («Σ₁» := (newschΓ.{g}).toGRA) («Σ₂» := Γ.toGRA) 0
    in_subG_general Γ «Σ»

namespace SchA

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [hsub : subHG Γ «Σ»] [hinv : invGS Γ «Σ» α] [hcris : crisG Γ «Σ» α β τ]
variable [hsch : schGS Γ «Σ» α]

include hsub hinv hcris hsch

@[rocq_alias JoinFrag]
def JoinFrag (dq : Qp) (mtid : Nat) (postS : SchPost.{g} α) : iProp «Σ» :=
  let _ : inG (joinRA α) «Σ» := (inferInstance : schGS Γ «Σ» α).toschGpreS.inG_join
  own (inferInstance : schGS Γ «Σ» α).join_name
    (GMapView.frag (F := Qp) mtid (DFrac.own dq) (Agree.toAgree postS) : joinRA α)

@[rocq_alias JoinHandle]
def JoinHandle (mtid : Nat) (postS : SchPost.{g} α) : iProp «Σ» :=
  JoinFrag (Γ := Γ) («Σ» := «Σ») (α := α) ((1 : Qp) / 4) mtid postS

@[rocq_alias JoinAuth]
def JoinAuth (m : GMap Nat (Agree (SchPost.{g} α))) : iProp «Σ» :=
  let _ : inG (joinRA α) «Σ» := (inferInstance : schGS Γ «Σ» α).toschGpreS.inG_join
  own (inferInstance : schGS Γ «Σ» α).join_name
    (GMapView.auth (F := Qp) (DFrac.own (1 : Qp)) m : joinRA α)

@[rocq_alias TidFrag]
def TidFrag (mtid stid : Nat) : iProp «Σ» :=
  let _ : inG newtidRA.{g} «Σ» := (inferInstance : schGS Γ «Σ» α).toschGpreS.inG_tid
  own (inferInstance : schGS Γ «Σ» α).tid_name
    (ULift.up
      (GMapView.frag (F := Qp) mtid (DFrac.own (1 : Qp)) (Agree.toAgree stid)) :
      newtidRA.{g})

@[rocq_alias Tid]
def Tid (mtid stid : Nat) : iProp «Σ» :=
  BIBase.sep
    (TidFrag (Γ := Γ) («Σ» := «Σ») (α := α) mtid stid)
    (BIBase.sep (TID stid) (YIELD stid))

@[rocq_alias TidAuth]
def TidAuth (m : GMap Nat Nat) : iProp «Σ» :=
  let _ : inG newtidRA.{g} «Σ» := (inferInstance : schGS Γ «Σ» α).toschGpreS.inG_tid
  own (inferInstance : schGS Γ «Σ» α).tid_name
    (ULift.up
      (GMapView.auth (F := Qp) (DFrac.own (1 : Qp))
        (Iris.Std.PartialMap.map (Agree.toAgree (α := Nat)) m)) : newtidRA.{g})

@[rocq_alias PYIP]
def PYIP (x : Nat × Nat) : iProp «Σ» :=
  TidFrag (Γ := Γ) («Σ» := «Σ») (α := α) x.1 x.2

omit hinv hcris in
@[rocq_alias Tid_Auth_Tid]
theorem Tid_Auth_Tid (m : GMap Nat Nat) (mtid stid : Nat) :
    iprop(TidAuth (Γ := Γ) («Σ» := «Σ») (α := α) m ∗
      TidFrag (Γ := Γ) («Σ» := «Σ») (α := α) mtid stid) ⊢
    iprop(⌜PartialMap.get? m mtid = some stid⌝ : iProp «Σ») := by
  unfold TidAuth TidFrag
  refine BIBase.Entails.trans
    (own_valid_2 («Σ» := «Σ») (inferInstance : schGS Γ «Σ» α).tid_name
      (ULift.up
        (GMapView.auth (F := Qp) (DFrac.own (1 : Qp))
          (Iris.Std.PartialMap.map (Agree.toAgree (α := Nat)) m)) : newtidRA.{g})
      (ULift.up
        (GMapView.frag (F := Qp) mtid (DFrac.own (1 : Qp))
          (Agree.toAgree stid)) : newtidRA.{g})) ?_
  apply pure_mono
  intro hv
  change ✓ ((GMapView.auth (F := Qp) (DFrac.own (1 : Qp))
          (Iris.Std.PartialMap.map (Agree.toAgree (α := Nat)) m) :
        GMapView.GMapViewUR Qp Nat (Agree Nat)) •
      GMapView.frag (F := Qp) mtid (DFrac.own (1 : Qp)) (Agree.toAgree stid)) at hv
  obtain ⟨_, _hdp, _hdq, hlookup, _hv', hincl⟩ :=
    GMapView.both_dfrac_valid_discrete_total
      (DFrac.own (1 : Qp)) (Iris.Std.PartialMap.map (Agree.toAgree (α := Nat)) m)
      mtid (DFrac.own (1 : Qp)) (Agree.toAgree stid) hv
  rw [lookup_fmap] at hlookup
  cases hm : PartialMap.get? m mtid with
  | none =>
      rw [hm] at hlookup
      cases hlookup
  | some stid' =>
      rw [hm] at hlookup
      injection hlookup with hv'
      have hstid : stid = stid' := Discrete.Agree.toAgree_included_L (by simpa [hv'] using hincl)
      rw [hstid]

@[rocq_alias fspec_sch]
def fspec_sch (E : CoPset) (fsp : fspec.{g+1} «Σ») : fspec.{g+1} «Σ» :=
  fspec_winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) E
    (fspec_mk («meta» := (Nat × Nat) × fsp.«meta»)
      (fun x varg arg =>
        BIBase.sep
          (Tid (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) x.1.2 x.1.1)
          (fsp.precond x.2 varg arg))
      (fun x vret ret =>
        BIBase.sep
          (Tid (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) x.1.2 x.1.1)
          (fsp.postcond x.2 vret ret)))

@[rocq_alias SchA.fspec_spawnable]
def fspec_spawnable (fsp : fspec_rel.{g+1} «Σ»)
    (pre : SAny.t.{g} → SAny.t.{g} → iProp «Σ»)
    (postS : SchPost.{g} α) : iProp «Σ» :=
  fspec_imply fsp
    (fspec_sch (hsub := hsub) (hcris := hcris) (hsch := hsch) (⊤ : CoPset)
      (fspec_mk («meta» := SchUnit.{g})
        (fun _ varg arg =>
          iprop(∃ svarg : SAny.t.{g}, ∃ sarg : SAny.t.{g},
            ⌜varg = (svarg↑) ∧ arg = (sarg↑)⌝ ∗ pre svarg sarg))
        (fun _ vret ret =>
          iprop(∃ svret : SAny.t.{g}, ∃ sret : SAny.t.{g},
          ⌜vret = (svret↑) ∧ ret = (sret↑)⌝ ∗
              interp_cond («Σ» := «Σ») (α := α) (β := β) (postS svret sret)))))

@[rocq_alias SchA.fspec_sch_spawnable]
theorem fspec_sch_spawnable (E1 E2 : CoPset) (fsp1 fsp2 : fspec.{g+1} «Σ»)
    (HE : E1 ⊆ E2) :
    ⊢@{iProp «Σ»} iprop(fspec_imply (fspec_to_rel fsp1) (fspec_to_rel fsp2) -∗
      fspec_imply
        (fspec_to_rel (fspec_sch (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (hsub := hsub) (hcris := hcris) (hsch := hsch) E1 fsp1))
        (fspec_to_rel (fspec_sch (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (hsub := hsub) (hcris := hcris) (hsch := hsch) E2 fsp2))) := by
  unfold fspec_imply
  iintro S
  iintro %P2
  iintro %Q2
  iintro %hPQ2
  rcases hPQ2 with ⟨x2, hP2, hQ2⟩
  subst P2
  subst Q2
  rcases x2 with ⟨⟨stid, mtid⟩, x2⟩
  iintro %varg
  iintro %arg
  iintro Pre
  iunfold fspec_sch, fspec_winv in Pre
  icases Pre with ⟨W, ⟨HTid, Pre⟩⟩
  ihave Sx := S $$ %(fsp2.precond x2) %(fsp2.postcond x2)
  ihave SxRel : iprop(∀ varg arg, fsp2.precond x2 varg arg o==∗
      ∃ P0 Q0 : Any.t.{g+1} → Any.t.{g+1} → iProp «Σ»,
        ⌜fspec_to_rel fsp1 P0 Q0⌝ ∧
          P0 varg arg ∗ ∀ vret ret, Q0 vret ret o==∗ fsp2.postcond x2 vret ret) $$
      [Sx]
  · iapply Sx
    ipure_intro
    exact fspec_to_rel_satisfy fsp2 x2
  ihave Hupd : iprop(o=> ∃ P0 Q0 : Any.t.{g+1} → Any.t.{g+1} → iProp «Σ»,
      ⌜fspec_to_rel fsp1 P0 Q0⌝ ∧
        P0 varg arg ∗ ∀ vret ret, Q0 vret ret o==∗ fsp2.postcond x2 vret ret) $$
      [SxRel Pre]
  · iapply SxRel $$ %varg %arg
    iexact Pre
  imod Hupd with ⟨%P1, %Q1, Hrel1, Pre1, Post1⟩
  icases Hrel1 with %hRel1
  rcases hRel1 with ⟨x1, hP1, hQ1⟩
  subst P1
  subst Q1
  iapply own_bupd_intro
  iexists (fun varg arg => iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α)
    (β := β) (E1, E1) ∗
    Tid (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mtid stid ∗
    fsp1.precond x1 varg arg))
  iexists (fun vret ret => iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α)
    (β := β) (E1, E1) ∗
    Tid (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mtid stid ∗
    fsp1.postcond x1 vret ret))
  isplit
  · ipure_intro
    show fspec_to_rel (fspec_sch (Γ := Γ) («Σ» := «Σ») (α := α)
      (β := β) (hsub := hsub) (hcris := hcris) (hsch := hsch) E1 fsp1) _ _
    refine ⟨((stid, mtid), x1), ?_, ?_⟩ <;> rfl
  · have hEUnion : (E2 \ E1) ∪ E1 = E2 := by set_solver
    have hSplit := winv_split (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (E2 \ E1) E1 (E2 \ E1) E1 (by set_solver) (by set_solver)
    have hRw : (((E2 \ E1) ∪ E1, (E2 \ E1) ∪ E1) : CoPset × CoPset) =
        (E2, E2) := by
      rw [hEUnion]
    rw [hRw] at hSplit
    ihave ⟨Wrest, W1⟩ := hSplit $$ W
    isplitl [W1 HTid Pre1]
    · isplitl [W1]
      · iexact W1
      · isplitl [HTid]
        · iexact HTid
        · iexact Pre1
    · iintro %vret
      iintro %ret
      iintro Post
      icases Post with ⟨W1, ⟨HTid, Post⟩⟩
      imod Post1 $$ Post with Post2
      ihave Hpair : iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α)
          (β := β) (E2 \ E1, E2 \ E1) ∗
          winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (E1, E1)) $$
        [Wrest W1]
      · isplitl [Wrest]
        · iexact Wrest
        · iexact W1
      have hMerge := winv_merge (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (E2 \ E1) E1 (E2 \ E1) E1
      rw [hRw] at hMerge
      imod hMerge $$ Hpair with ⟨W, _⟩
      iapply own_bupd_intro
      iunfold fspec_sch, fspec_winv
      isplitl [W]
      · iexact W
      · isplitl [HTid]
        · iexact HTid
        · iexact Post2

@[rocq_alias SchA.fn_spawnable]
def fn_spawnable (sp_user : specmap.{g+1} «Σ») (fn : String)
    (pre : SAny.t.{g} → SAny.t.{g} → iProp «Σ»)
    (postS : SchPost.{g} α) : iProp «Σ» :=
  BIBase.exists (fun fsp : fspec_rel.{g+1} «Σ» =>
    BIBase.sep
      (BIBase.pure (PartialMap.get? sp_user.1 (fname.funid fn) = some fsp))
      (fspec_spawnable (hcris := hcris) fsp pre postS))

@[rocq_alias SchA.inner_spawn_spec]
def inner_spawn_spec (sp_user : specmap.{g+1} «Σ») : fspec.{g+1} «Σ» :=
  fspec_mk («meta» := SchUnit.{g})
    (fun _ varg arg =>
      iprop(∃ stid : Nat, ∃ pre : SAny.t.{g} → SAny.t.{g} → iProp «Σ»,
        ∃ postS : SchPost.{g} α, ∃ fvarg : SAny.t.{g},
        ∃ farg : SAny.t.{g}, ∃ fn : String, ∃ mtid : Nat,
          ⌜varg = (((fn, fvarg) : String × SAny.t.{g})↑) ∧
            arg = (((fn, farg) : String × SAny.t.{g})↑)⌝ ∗
          term(fn_spawnable (hcris := hcris) sp_user fn pre postS) ∗
          winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) ((⊤ : CoPset), (⊤ : CoPset)) ∗
          term(Tid (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) mtid stid) ∗
          pre fvarg farg ∗
          term(JoinFrag (Γ := Γ) («Σ» := «Σ») (α := α) ((3 : Qp) / 4) mtid postS)))
    (fun _ vret _ =>
      iprop(∃ vr : SAny.t.{g}, ⌜vret = (vr↑)⌝ ∗ False))

@[rocq_alias SchA.spawn_spec]
def spawn_spec (sp_user : specmap.{g+1} «Σ») : fspec.{g+1} «Σ» :=
  fspec_mk («meta» :=
      (SAny.t.{g} → SAny.t.{g} → iProp «Σ») × SchPost.{g} α)
    (fun x varg arg =>
      let pre := x.1
      let postS := x.2
      iprop(∃ fvarg : SAny.t.{g}, ∃ farg : SAny.t.{g}, ∃ fn : String,
        ⌜varg = (((fn, fvarg) : String × SAny.t.{g})↑) ∧
          arg = (((fn, farg) : String × SAny.t.{g})↑)⌝ ∗
        term(fn_spawnable (hcris := hcris) sp_user fn pre postS) ∗
        pre fvarg farg))
    (fun x vret ret =>
      let postS := x.2
      iprop(∃ tid : Nat, ⌜vret = ((ULift.up tid : SchNat.{g})↑) ∧
          ret = ((ULift.up tid : SchNat.{g})↑)⌝ ∗
        term(JoinHandle (Γ := Γ) («Σ» := «Σ») (α := α) tid postS)))

@[rocq_alias SchA.yield_spec]
def yield_spec (E : CoPset) : fspec.{g+1} «Σ» :=
  fspec_sch (hsub := hsub) (hcris := hcris) (hsch := hsch) E
    (fspec_mk («meta» := SchUnit.{g})
      (fun _ varg arg =>
        iprop(⌜arg = varg ∧ varg = ((ULift.up () : SchUnit.{g})↑)⌝))
      (fun _ vret ret =>
        iprop(⌜ret = vret ∧ vret = ((ULift.up () : SchUnit.{g})↑)⌝)))

@[rocq_alias SchA.join_spec]
def join_spec (E : CoPset) : fspec.{g+1} «Σ» :=
  fspec_sch (hsub := hsub) (hcris := hcris) (hsch := hsch) E
    (fspec_mk («meta» := SchPost.{g} α)
      (fun postS varg arg =>
        iprop(∃ tid : Nat, ⌜arg = ((ULift.up tid : SchNat.{g})↑) ∧
            varg = ((ULift.up tid : SchNat.{g})↑)⌝ ∗
          term(JoinHandle (Γ := Γ) («Σ» := «Σ») (α := α) tid postS)))
      (fun postS vret ret =>
        iprop(∃ vsret : SAny.t.{g}, ∃ sret : SAny.t.{g},
          ⌜vret = ((some vsret : Option SAny.t.{g})↑) ∧
            ret = ((some sret : Option SAny.t.{g})↑)⌝ ∗
          interp_cond («Σ» := «Σ») (α := α) (β := β) (postS vsret sret))))

@[rocq_alias SchA.sp]
def sp (sp_user : specmap.{g+1} «Σ») (E : CoPset) : specmap.{g+1} «Σ» :=
  (PartialMap.ofList
    [(fname.funid (fn_name SchHdr._spawn.{g}),
        fspec_to_rel (inner_spawn_spec (hcris := hcris) (hsch := hsch) sp_user)),
     (fname.funid (fn_name SchHdr.spawn.{g}),
        fspec_to_rel (spawn_spec (Γ := Γ) («Σ» := «Σ») (α := α)
          (hsub := hsub) (hcris := hcris) (hsch := hsch) sp_user)),
     (fname.funid (fn_name SchHdr.yield.{g}),
        fspec_to_rel (yield_spec (hsub := hsub) (hcris := hcris) (hsch := hsch) E)),
     (fname.funid (fn_name SchHdr.join.{g}),
        fspec_to_rel (join_spec (hsub := hsub) (hcris := hcris) (hsch := hsch) E))],
   false)

@[rocq_alias SchA.scopes]
def scopes : List String := [SCH]

@[rocq_alias SchA.v_ths]
def v_ths : key := SCH ↯ "ths"

@[rocq_alias SchA.v_tid]
def v_tid : key := SCH ↯ "tid"

@[rocq_alias SchA.inner_spawn]
def inner_spawn : String × SAny.t.{g} → itree (crisE.{g+1} «Σ») SchUnit.{g} :=
  fun
  | (fn, arg) =>
      rv <- ccallN (E := crisE.{g+1} «Σ»)
        (fnsig fn (fntyp SAny.t.{g} SAny.t.{g})) arg ;;
      ths <- cgetN (E := crisE.{g+1} «Σ») (T := thpool.{g}) v_ths ;;
      tid <- cgetN (E := crisE.{g+1} «Σ») (T := SchNat.{g}) v_tid ;;
      r <- match ths[tid.down]? with
        | some (stid, _) =>
            cput (E := crisE.{g+1} «Σ») v_ths (ths.set tid.down (stid, some rv)) ;;;
            Sch.terminate (E := crisE.{g+1} «Σ»)
        | none => triggerNB (E := crisE.{g+1} «Σ») (A := Unit) ;;
      Ret (E := crisE.{g+1} «Σ») (R := SchUnit.{g}) (ULift.up r)

@[rocq_alias SchA.spawn]
def spawn : String × SAny.t.{g} → itree (crisE.{g+1} «Σ») SchNat.{g} :=
  fun
  | (fn, arg) =>
      ths <- cgetN (E := crisE.{g+1} «Σ») (T := thpool.{g}) v_ths ;;
      newStid <- trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ») EventNat.{g+1}
        (callE.Spawn (fn_name SchHdr._spawn.{g})
          (Any.upcast (T := String × SAny.t.{g}) (fn, arg))) ;;
      cput (E := crisE.{g+1} «Σ») v_ths (ths ++ [(newStid.down, none)]) ;;;
      Ret (E := crisE.{g+1} «Σ») (R := SchNat.{g}) (ULift.up ths.length)

@[rocq_alias SchA.yield]
def yield : SchUnit.{g} → itree (crisE.{g+1} «Σ») SchUnit.{g} :=
  fun _ =>
    ths <- cgetN (E := crisE.{g+1} «Σ») (T := thpool.{g}) v_ths ;;
    tid <- trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ») EventNat.{g+1}
      callE.GetTid ;;
    mtid <- cgetN (E := crisE.{g+1} «Σ») (T := SchNat.{g}) v_tid ;;
    (match ths[mtid.down]? with
      | some (stid, _) =>
          if stid = tid.down then
            Ret (E := crisE.{g+1} «Σ») (R := Unit) ()
          else
            triggerNB (E := crisE.{g+1} «Σ») (A := Unit)
      | none => triggerNB (E := crisE.{g+1} «Σ») (A := Unit)) ;;;
    p <- choose_index (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) ths ;;
    cput (E := crisE.{g+1} «Σ») v_tid (ULift.up p.1 : SchNat.{g}) ;;;
    trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ») EventUnit.{g+1}
      (callE.Yield p.2) ;;;
    Ret (E := crisE.{g+1} «Σ») (R := SchUnit.{g}) (ULift.up ())

@[rocq_alias SchA.join]
def join (tid : SchNat.{g}) : itree (crisE.{g+1} «Σ») (Option SAny.t.{g}) :=
  orv <- iterC (E := crisE.{g+1} «Σ») (R := Option SAny.t.{g}) (I := Unit)
    (fun _ =>
      ths <- cgetN (E := crisE.{g+1} «Σ») (T := thpool.{g}) v_ths ;;
      match ths[tid.down]? with
      | none => Ret (E := crisE.{g+1} «Σ») (R := Unit ⊕ Option SAny.t.{g}) (Sum.inr none)
      | some (_, some rv) =>
          Ret (E := crisE.{g+1} «Σ») (R := Unit ⊕ Option SAny.t.{g}) (Sum.inr (some rv))
      | some (_, none) =>
          ccallN (E := crisE.{g+1} «Σ») SchHdr.yield.{g} (ULift.up ()) ;;;
          Ret (E := crisE.{g+1} «Σ») (R := Unit ⊕ Option SAny.t.{g}) (Sum.inl ()))
    () ;;
  Ret (E := crisE.{g+1} «Σ») (R := Option SAny.t.{g}) orv

@[rocq_alias SchA.fnsems]
def fnsems (sp_user : specmap.{g+1} «Σ») (E : CoPset) : fnsemmap.{g+1} «Σ» :=
  PartialMap.insert
    (PartialMap.insert
      (PartialMap.insert
        (PartialMap.singleton (fname.funid (fn_name SchHdr._spawn.{g}))
          (some (msk_scp scopes msk_true,
            (fsp_some (fspec_to_rel (inner_spawn_spec (hcris := hcris) (hsch := hsch) sp_user)),
             cfunN (E := crisE.{g+1} «Σ») SchHdr._spawn.{g}
              (inner_spawn («Σ» := «Σ»))))))
        (fname.funid (fn_name SchHdr.spawn.{g}))
          (some (msk_scp scopes msk_true,
            (fsp_some (fspec_to_rel (spawn_spec (Γ := Γ) («Σ» := «Σ») (α := α)
              (hsub := hsub) (hcris := hcris) (hsch := hsch) sp_user)),
             cfunN (E := crisE.{g+1} «Σ») SchHdr.spawn.{g}
              (spawn («Σ» := «Σ»))))))
      (fname.funid (fn_name SchHdr.yield.{g}))
        (some (msk_scp scopes msk_true,
          (fsp_some (fspec_to_rel (yield_spec (hsub := hsub) (hcris := hcris) (hsch := hsch) E)),
           cfunN (E := crisE.{g+1} «Σ») SchHdr.yield.{g}
            (yield (Γ := Γ) («Σ» := «Σ») (α := α) (β := β))))))
    (fname.funid (fn_name SchHdr.join.{g}))
      (some (msk_scp scopes msk_true,
        (fsp_some (fspec_to_rel (join_spec (hsub := hsub) (hcris := hcris) (hsch := hsch) E)),
         cfunN (E := crisE.{g+1} «Σ») SchHdr.join.{g}
          (join («Σ» := «Σ»)))))

@[rocq_alias SchA.initial_st]
def initial_st : initMap.{g+1} :=
  SchI.initial_st

omit hsub hinv hcris hsch in
private theorem v_tid_ne_v_ths : v_tid ≠ v_ths := by
  intro h
  unfold v_tid v_ths sf at h
  simp at h

omit hsub hinv hcris hsch in
private theorem scope_v_ths : (v_ths).1 ∈ scopes := by
  unfold v_ths scopes sf
  simp

omit hsub hinv hcris hsch in
private theorem scope_v_tid : (v_tid).1 ∈ scopes := by
  unfold v_tid scopes sf
  simp

@[rocq_alias SchA.smod]
def smod (sp_user : specmap.{g+1} «Σ») (E : CoPset) : SMod.t.{g+1} «Σ» :=
  { scopes := scopes
    fnsems := fnsems (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (hsub := hsub) (hcris := hcris) (hsch := hsch) sp_user E
    initial_st := initial_st
    sorted_scopes := by
      unfold scopes
      prove_nodup
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      cases hlookup :
          PartialMap.get?
            (fnsems (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              (hsub := hsub) (hcris := hcris) (hsch := hsch) sp_user E) fno with
      | none =>
          rw [hlookup] at hx
          cases hx
      | some opt =>
          cases opt with
          | none =>
              rw [hlookup] at hx
              cases hx
          | some y =>
              rw [hlookup] at hx
              simp at hx
              subst x
              unfold fnsems at hlookup
              rw [Iris.Std.lookup_insert_Some] at hlookup
              rcases hlookup with h | hlookup
              · rcases h with ⟨_, hy⟩
                injection hy with hy'
                subst y
                constructor
                · intro k v hmask
                  simp [msk_scp] at hmask
                  exact of_decide_eq_true hmask
                · intro k hmask
                  simp [msk_scp] at hmask
                  exact of_decide_eq_true hmask
              · rcases hlookup with ⟨_, hlookup⟩
                rw [Iris.Std.lookup_insert_Some] at hlookup
                rcases hlookup with h | hlookup
                · rcases h with ⟨_, hy⟩
                  injection hy with hy'
                  subst y
                  constructor
                  · intro k v hmask
                    simp [msk_scp] at hmask
                    exact of_decide_eq_true hmask
                  · intro k hmask
                    simp [msk_scp] at hmask
                    exact of_decide_eq_true hmask
                · rcases hlookup with ⟨_, hlookup⟩
                  rw [Iris.Std.lookup_insert_Some] at hlookup
                  rcases hlookup with h | hlookup
                  · rcases h with ⟨_, hy⟩
                    injection hy with hy'
                    subst y
                    constructor
                    · intro k v hmask
                      simp [msk_scp] at hmask
                      exact of_decide_eq_true hmask
                    · intro k hmask
                      simp [msk_scp] at hmask
                      exact of_decide_eq_true hmask
                  · rcases hlookup with ⟨_, hlookup⟩
                    rw [Iris.Std.lookup_singleton_Some] at hlookup
                    rcases hlookup with ⟨_, hy⟩
                    injection hy with hy'
                    subst y
                    constructor
                    · intro k v hmask
                      simp [msk_scp] at hmask
                      exact of_decide_eq_true hmask
                    · intro k hmask
                      simp [msk_scp] at hmask
                      exact of_decide_eq_true hmask
    well_scoped_init := by
      intro k hk
      change (PartialMap.get? initial_st k).isSome = true at hk
      unfold initial_st SchI.initial_st at hk
      by_cases htid : k = v_tid
      · subst k
        exact scope_v_tid
      · rw [Iris.Std.lookup_insert_ne (by intro h; exact htid h.symm)] at hk
        by_cases hths : k = v_ths
        · subst k
          exact scope_v_ths
        · rw [Iris.Std.lookup_singleton_ne (by intro h; exact hths h.symm)] at hk
          simp at hk
    nodup_init := by
      intro _
      unfold initial_st SchI.initial_st
      rw [Iris.Std.map_Forall_insert]
      · constructor
        · rfl
        · rw [Iris.Std.map_Forall_singleton]
          rfl
      · rw [Iris.Std.lookup_singleton_ne (by
          intro h
          exact v_tid_ne_v_ths h.symm)] }

@[rocq_alias SchA.init_cond]
def init_cond : iProp «Σ» :=
  let postS : SchPost.{g} α :=
    fun _ _ => Sigma.mk 0 (SPropBi.syn_emp (τ := τ) (α := α) (n := 0))
  BIBase.sep
    (TidAuth (Γ := Γ) («Σ» := «Σ») (α := α)
      (PartialMap.singleton 0 0 : GMap Nat Nat))
    (JoinAuth (Γ := Γ) («Σ» := «Σ») (α := α)
      (PartialMap.singleton 0 (Agree.toAgree postS) :
        GMap Nat (Agree (SchPost.{g} α))))

@[rocq_alias SchA.t]
def t (sp_user sp : specmap.{g+1} «Σ») : Mod.t.{g+1} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) sp
    (smod (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (hsub := hsub) (hcris := hcris) (hsch := hsch) sp_user (⊤ : CoPset))

end SchA

@[rocq_alias sch_alloc]
theorem sch_alloc {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
    {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
    [hsub : subHG Γ «Σ»] [hinv : invGS Γ «Σ» α] [hcris : crisG Γ «Σ» α β τ]
    [hpre : schGpreS Γ «Σ» α] :
    ⊢@{iProp «Σ»} o=> ∃ (hsch : schGS Γ «Σ» α),
      SchA.init_cond (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
        (hsub := hsub) (hcris := hcris) (hsch := hsch) ∗
      SchA.TidFrag (Γ := Γ) («Σ» := «Σ») (α := α) (hsch := hsch) 0 0 := by
  let tidMap : GMap Nat (Agree Nat) :=
    Iris.Std.PartialMap.map (Agree.toAgree (α := Nat)) (PartialMap.singleton 0 0 : GMap Nat Nat)
  let tidAuth : GMapView.GMapViewUR Qp Nat (Agree Nat) :=
    GMapView.auth (F := Qp) (DFrac.own (1 : Qp)) tidMap
  let tidFrag : GMapView.GMapViewUR Qp Nat (Agree Nat) :=
    GMapView.frag (F := Qp) 0 (DFrac.own (1 : Qp)) (Agree.toAgree 0)
  imod (own_alloc («Σ» := «Σ»)
    (A := newtidRA.{g})
    (iA := hpre.inG_tid)
    (a := ((ULift.up tidAuth : newtidRA.{g}) • ULift.up tidFrag))
    (by
      change ✓ (tidAuth • tidFrag)
      rw [GMapView.both_dfrac_valid_discrete]
      refine ⟨Agree.toAgree 0, DFrac.own (1 : Qp), ?_, ?_, ?_, ?_⟩
      · exact Discrete.DFrac.valid_own_one
      · unfold tidMap
        rw [lookup_fmap]
        rw [LawfulPartialMap.get?_singleton_eq rfl]
        rfl
      · exact ⟨Discrete.DFrac.valid_own_one, Iris.Agree.toAgree_valid⟩
      · exact Discrete.CMRA.inc_refl _)) as (γt) HT
  let postS : SchPost.{g} α :=
    fun _ _ => Sigma.mk 0 (SPropBi.syn_emp (τ := τ) (α := α) (n := 0))
  let joinAuth : joinRA α :=
    GMapView.auth (F := Qp) (DFrac.own (1 : Qp))
      (PartialMap.singleton 0 (Agree.toAgree postS) : GMap Nat (Agree (SchPost.{g} α)))
  imod (own_alloc («Σ» := «Σ»)
    (A := joinRA α)
    (iA := hpre.inG_join)
    (a := joinAuth)
    (by
      unfold joinAuth
      exact GMapView.auth_valid
        (PartialMap.singleton 0 (Agree.toAgree postS) :
          GMap Nat (Agree (SchPost.{g} α))))) as (γj) HJ
  let hsch : schGS Γ «Σ» α :=
    { toschGpreS := hpre
      join_name := γj
      tid_name := γt }
  ieval (rewrite [own_op γt (ULift.up tidAuth : newtidRA.{g})
    (ULift.up tidFrag : newtidRA.{g})]) in HT
  icases HT with ⟨HTauth, HTfrag⟩
  iapply own_bupd_intro
  iexists hsch
  unfold SchA.init_cond SchA.TidAuth SchA.TidFrag SchA.JoinAuth
  isplitl [HTauth HJ]
  · isplitl [HTauth]
    · unfold tidAuth tidMap
      iexact HTauth
    · unfold joinAuth
      iexact HJ
  · unfold tidFrag
    iexact HTfrag

section Sch

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [stateGS «Σ»]
variable [schGS Γ «Σ» α]

@[rocq_alias spawn_f]
def spawn_f (fn : String) (arg : SAny.t.{g}) (fsp : fspec.{g+1} «Σ») :
    itree (crisE.{g+1} «Σ») Nat :=
  R <- trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
    (SchPost.{g} α) (coreE.Choose (SchPost.{g} α)) ;;
  trigger (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ») EventUnit.{g+1}
    (agE.Guarantee
      (BIBase.forall (fun mtid : Nat =>
      BIBase.forall (fun stid : Nat =>
        BIBase.wand
          (winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            ((⊤ : CoPset), (⊤ : CoPset)))
          (BIBase.wand
            (SchA.Tid (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              (τ := τ) mtid stid)
            (BIBase.exists (fun PQ : FSpec.{g+1} «Σ» (fspec_to_rel fsp) =>
              BIBase.sep
                (PQ.Precond (arg↑) (arg↑))
                (BIBase.forall (fun ret : Any.t.{g+1} =>
                 BIBase.forall (fun vret : Any.t.{g+1} =>
                  BIBase.wand
                    (PQ.Postcond ret vret)
                    (BIBase.exists (fun sret : SAny.t.{g} =>
                     BIBase.exists (fun svret : SAny.t.{g} =>
                      BIBase.sep
                        (BIBase.pure (ret = (sret↑) ∧ vret = (svret↑)))
                        (BIBase.sep
                          (winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                            ((⊤ : CoPset), (⊤ : CoPset)))
                          (BIBase.sep
                            (SchA.Tid (Γ := Γ) («Σ» := «Σ») (α := α)
                              (β := β) (τ := τ) mtid stid)
                            (interp_cond («Σ» := «Σ») (α := α) (β := β)
                              (R sret svret))))))))))))))))) ;;;
  tid <- ccallU (E := crisE.{g+1} «Σ») SchHdr.spawn.{g} (fn, arg) ;;
  trigger (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ») EventUnit.{g+1}
    (agE.Assume (SchA.JoinHandle (Γ := Γ) («Σ» := «Σ») (α := α) tid.down R)) ;;;
  Ret (E := crisE.{g+1} «Σ») (R := Nat) tid.down

local instance cProgNormS_sandbox_trans_bind
    {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
    {β : GATIntp.t (iProp «Σ») α} [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (msk : emask.{g+1} «Σ») (sp : specmap.{g+1} «Σ») {R : Type r} {S : Type s}
    (itr : itree (crisE.{g+1} «Σ») R)
    (ktr : R → itree (crisE.{g+1} «Σ») S) :
    CProgNormS (SB.sandbox msk
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ITree.bind itr ktr)))
      (ITree.bind (SB.sandbox msk (SModTr.trans (Γ := Γ) (α := α) (β := β) sp itr))
        (fun x => SB.sandbox msk
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ktr x)))) where
  eq := by
    rw [SRed.bind, SBRed.bind]

local instance cProgNormT_sandbox_trans_bind
    {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
    {β : GATIntp.t (iProp «Σ») α} [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (msk : emask.{g+1} «Σ») (sp : specmap.{g+1} «Σ») {R : Type r} {S : Type s}
    (itr : itree (crisE.{g+1} «Σ») R)
    (ktr : R → itree (crisE.{g+1} «Σ») S) :
    CProgNormT (SB.sandbox msk
        (SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ITree.bind itr ktr)))
      (ITree.bind (SB.sandbox msk (SModTr.trans (Γ := Γ) (α := α) (β := β) sp itr))
        (fun x => SB.sandbox msk
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp (ktr x)))) where
  eq := by
    rw [SRed.bind, SBRed.bind]

local instance cProgNormS_sandbox_trans_unwrapU_none
    {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
    {β : GATIntp.t (iProp «Σ») α} [subHG Γ «Σ»] [invGS Γ «Σ» α] [concGS «Σ»]
    (msk : emask.{g+1} «Σ») (sp : specmap.{g+1} «Σ») {X : Type u} :
    CProgNormS
      (SB.sandbox msk (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (unwrapU (E := crisE.{g+1} «Σ») (none : Option X))))
      (impossibleU (E := crisE.{g+1} «Σ») (A := X)) where
  eq := by
    rw [unwrapU_unwrapUK, SRed.unwrapUK, SBRed.unwrapUK]
    rfl

local instance cProgNormS_bind_impossibleU
    {«Σ» : GRA.{g+2}} {X : Type u} {R : Type r}
    (ktr : X → itree (crisE.{g+1} «Σ») R) :
    CProgNormS (ITree.bind (impossibleU (E := crisE.{g+1} «Σ») (A := X)) ktr)
      (msim_take_src (X := EventProp.{g+1} False)
        (fun v : EventProp.{g+1} False => False.elim v.down.down)) where
  eq := by
    rw [impossibleU_bind]
    unfold impossibleU msim_take_src
    rfl

@[rocq_alias wsim_spawn_f_src]
theorem wsim_spawn_f_src.{rs, rt}
    (fn : String) (arg : SAny.t.{g}) (fsp : fspec.{g+1} «Σ») (Q : SchPost.{g} α)
    (fl_s fl_t : GMap fname (Option (fbody.{g+1} «Σ»)))
    (Ist : iProp «Σ») (Es : CoPset)
    (grel : isim_rel.{g+1, rs, rt} «Σ») {R_s : Type rs} {R_t : Type rt}
    (RR : retr_type.{g+1, rs, rt} «Σ» R_s R_t) (p_s p_t : Bool)
    (msk_s : emask.{g+1} «Σ») (sp_s : specmap.{g+1} «Σ»)
    (k_s : Nat → itree (crisE.{g+1} «Σ») R_s)
    (msk_t : emask.{g+1} «Σ») (sp_t : specmap.{g+1} «Σ»)
    (k_t : Nat → itree (crisE.{g+1} «Σ») R_t)
    (Hsp_s : PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.spawn.{g})) = none)
    (Hsp_t : PartialMap.get? sp_t.1 (fname.funid (fn_name SchHdr.spawn.{g})) = none)
    (Hmsk_t :
      msk_t Any.t.{g+1}
        (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ») Any.t.{g+1}
          (callE.Call (fn_name SchHdr.spawn.{g})
            (Any.upcast (T := String × SAny.t.{g}) (fn, arg)))) = true) :
    let HX : iProp «Σ» :=
      BIBase.forall (fun mtid : Nat =>
      BIBase.forall (fun stid : Nat =>
        BIBase.wand
          (winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
            ((⊤ : CoPset), (⊤ : CoPset)))
          (BIBase.wand
            (SchA.Tid (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
              (τ := τ) mtid stid)
            (BIBase.exists (fun x : fsp.«meta» =>
              BIBase.sep (fsp.precond x (arg↑) (arg↑))
                (BIBase.forall (fun ret : Any.t.{g+1} =>
                 BIBase.forall (fun vret : Any.t.{g+1} =>
                  BIBase.wand (fsp.postcond x ret vret)
                    (iprop(∃ sret : SAny.t.{g}, ∃ svret : SAny.t.{g},
                      ⌜ret = (sret↑) ∧ vret = (svret↑)⌝ ∗
                      winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                        ((⊤ : CoPset), (⊤ : CoPset)) ∗
                      SchA.Tid (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                        (τ := τ) mtid stid ∗
                      interp_cond («Σ» := «Σ») (α := α) (β := β)
                        (Q sret svret)))))))))));
    ⊢@{iProp «Σ»} iprop(
      term(Ist) -∗
      term(HX) -∗
      (∀ tid,
        term(Ist) -∗
        SchA.JoinHandle (Γ := Γ) («Σ» := «Σ») (α := α) tid Q -∗
        wsim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          fl_s fl_t Ist (Es, Es) grel R_s R_t RR true true
          (k_s tid) (k_t tid)) -∗
      wsim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        fl_s fl_t Ist (Es, Es) grel R_s R_t RR p_s p_t
        (SB.sandbox msk_s
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
            (spawn_f (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) fn arg fsp)) >>= k_s)
        (SB.sandbox msk_t
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
            (Sch.spawn (E := crisE.{g+1} «Σ») (fn, arg))) >>= k_t)) := by
  iintro HIST Hx K
  unfold spawn_f Sch.spawn
  cStepsT
  rw [Hsp_t]
  cStepsT
  rw [Hmsk_t]
  cStepsT
  cStepsS
  cForceS Q
  cStepsS
  cForceS
  isplitl [Hx]
  · iintro %mtid %stid W T
    icases Hx $$ %mtid %stid W T with ⟨%x, Pre, Post⟩
    iexists (FSpec_mk (fsp.precond x) (fsp.postcond x) (fspec_to_rel_satisfy fsp x))
    isplitl [Pre]
    · iexact Pre
    · iexact Post
  cStepsS
  rw [Hsp_s]
  cStepsS
  let ev_call : crisE.{g+1} «Σ» Any.t.{g+1} :=
    subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ») Any.t.{g+1}
      (callE.Call (fn_name SchHdr.spawn.{g})
        (Any.upcast (T := String × SAny.t.{g}) (fn, arg)))
  cases Hmsk_s_call :
      msk_s Any.t.{g+1} ev_call with
  | false =>
      cStepsS
      iintro %bad
      exact False.elim bad.down.down
  | true =>
      cStepsS
      cStepsT
      wcall [HIST] as (ret) HIST
      cases Hret : Any.downcast (T := SchNat.{g}) ret with
      | none =>
          cStepsS
          iintro %bad
          exact False.elim bad.down.down
      | some tid =>
          cStepsS
          cStepsT
          let Pj : iProp «Σ» :=
            SchA.JoinHandle (Γ := Γ) («Σ» := «Σ») (α := α) tid.down Q
          let ev_assume : crisE.{g+1} «Σ» EventUnit.{g+1} :=
            subevent (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ») EventUnit.{g+1}
              (agE.Assume Pj)
          cases Hmsk_s_assume :
              msk_s EventUnit.{g+1} ev_assume with
          | false =>
              cStepsS
              iintro %bad
              exact False.elim bad.down.down
          | true =>
              cStepsS
              iintro ASM
              cStepsS
              ihave HK := K $$ %tid.down
              iapply HK $$ HIST ASM

@[rocq_alias wsim_spawn_f_tgt]
theorem wsim_spawn_f_tgt.{rs, rt}
    (fn : String) (arg : SAny.t.{g}) (fsp : fspec.{g+1} «Σ»)
    (sp_user : specmap.{g+1} «Σ»)
    (fl_s fl_t : GMap fname (Option (fbody.{g+1} «Σ»)))
    (Ist : iProp «Σ») (Es : CoPset)
    (grel : isim_rel.{g+1, rs, rt} «Σ») {R_s : Type rs} {R_t : Type rt}
    (RR : retr_type.{g+1, rs, rt} «Σ» R_s R_t) (p_s p_t : Bool)
    (msk_s : emask.{g+1} «Σ») (sp_s : specmap.{g+1} «Σ»)
    (k_s : Nat → itree (crisE.{g+1} «Σ») R_s)
    (msk_t : emask.{g+1} «Σ») (sp_t : specmap.{g+1} «Σ»)
    (k_t : Nat → itree (crisE.{g+1} «Σ») R_t)
    (Hsp_s : PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.spawn.{g})) =
      fsp_some (fspec_to_rel (SchA.spawn_spec (Γ := Γ) («Σ» := «Σ») (α := α)
        (β := β) (τ := τ) sp_user)))
    (Hsp_t : PartialMap.get? sp_t.1 (fname.funid (fn_name SchHdr.spawn.{g})) = none)
    (Hsp_user : PartialMap.get? sp_user.1 (fname.funid fn) = fsp_some (fspec_to_rel fsp))
    (Hmsk_t :
      msk_t Any.t.{g+1}
        (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ») Any.t.{g+1}
          (callE.Call (fn_name SchHdr.spawn.{g})
            (Any.upcast (T := String × SAny.t.{g}) (fn, arg)))) = true)
    (Himg : img_msk msk_t) :
    ⊢@{iProp «Σ»} iprop(
      term(Ist) -∗
      (∀ tid,
        term(Ist) -∗
        wsim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
          fl_s fl_t Ist (Es, Es) grel R_s R_t RR true true
          (k_s tid) (k_t tid)) -∗
      wsim (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        fl_s fl_t Ist (Es, Es) grel R_s R_t RR p_s p_t
        (SB.sandbox msk_s
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_s
            (Sch.spawn (E := crisE.{g+1} «Σ») (fn, arg))) >>= k_s)
        (SB.sandbox msk_t
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp_t
            (spawn_f (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
              fn arg fsp)) >>= k_t)) := by
  iintro HIST K
  rcases Himg with ⟨Ht, Hchoose, Ha, Har, Hg⟩
  unfold spawn_f Sch.spawn
  letI : COptionNorm
      (PartialMap.get? sp_s.1 (fname.funid (fn_name SchHdr.spawn.{g})))
      (some (fspec_to_rel (SchA.spawn_spec (Γ := Γ) (α := α) (β := β)
        (τ := τ) sp_user))) := ⟨Hsp_s⟩
  letI : COptionNorm
      (PartialMap.get? sp_t.1 (fname.funid (fn_name SchHdr.spawn.{g}))) none :=
    ⟨Hsp_t⟩
  let ev_choose_tgt : crisE.{g+1} «Σ» (SchPost.{g} α) :=
    subevent (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») (SchPost.{g} α)
      (coreE.Choose (SchPost.{g} α))
  letI : CMaskPass msk_t ev_choose_tgt := ⟨by
    simp [ev_choose_tgt, Hchoose]
  ⟩
  cStepsT
  iintro %Q
  cStepsT
  iintro GRT
  cStepsT
  rw [Hsp_t]
  cStepsT
  rw [Hmsk_t]
  cStepsT
  let pre : SAny.t.{g} → SAny.t.{g} → iProp «Σ» :=
    fun x y => iprop(⌜x = y⌝ ∗
      ∀ mtid stid,
        winv (Γ := Γ) (α := α) (β := β) (CoPset.full, CoPset.full) -∗
        term(SchA.Tid (Γ := Γ) (α := α) (β := β) (τ := τ) mtid stid) -∗
        ∃ PQ : FSpec.{g+1} «Σ» (fspec_to_rel fsp),
          PQ.Precond (x↑) (y↑) ∗
          ∀ ret vret,
            PQ.Postcond ret vret -∗
            ∃ sret : SAny.t.{g}, ∃ svret : SAny.t.{g},
              ⌜ret = (sret↑) ∧ vret = (svret↑)⌝ ∗
              winv (Γ := Γ) (α := α) (β := β) (CoPset.full, CoPset.full) ∗
              term(SchA.Tid (Γ := Γ) (α := α) (β := β) (τ := τ) mtid stid) ∗
              interp_cond (α := α) (β := β) (Q sret svret))
  cStepsS
  rw [Hsp_s]
  cStepsS
  simp only [SModTr.omask_check]
  cForceS (pre, Q)
  cForceS (Any.upcast (T := String × SAny.t.{g}) (fn, arg))
  cStepsS
  cForceS
  isplitl [GRT]
  · unfold SchA.spawn_spec
    simp
    iexists arg
    iexists arg
    iexists fn
    isplitl []
    · ipure_intro
      constructor <;> rfl
    · isplitl []
      · iunfold SchA.fn_spawnable
        iexists (fspec_to_rel fsp)
        isplitl []
        · ipure_intro
          simpa [fsp_some] using Hsp_user
        · unfold SchA.fspec_spawnable
          unfold fspec_imply
          iintro %P2
          iintro %Q2
          iintro %hPQ2
          rcases hPQ2 with ⟨x2, hP2, hQ2⟩
          subst P2
          subst Q2
          rcases x2 with ⟨⟨stid0, mtid0⟩, u⟩
          cases u
          iintro %varg
          iintro %arg0
          iintro Pre
          iunfold SchA.fspec_sch, fspec_winv in Pre
          icases Pre with ⟨wInv, rest⟩
          icases rest with ⟨hTid, preArg⟩
          icases preArg with ⟨%svarg, %sarg, hPureArg, hPreArg⟩
          icases hPureArg with %hargPair
          rcases hargPair with ⟨hvarg, harg0⟩
          icases hPreArg with ⟨hEq, hBody⟩
          icases hEq with %heq
          icases hBody $$ %mtid0 %stid0 wInv hTid with ⟨%PQ, pre0, post0⟩
          iapply own_bupd_intro
          iexists PQ.Precond
          iexists PQ.Postcond
          isplitl []
          · ipure_intro
            exact PQ.related
          · isplitl [pre0]
            · rw [hvarg, harg0]
              iexact pre0
            · iintro %vret
              iintro %ret
              iintro q
              icases post0 $$ %vret %ret q with
                ⟨%sret, %svret, hPureRet, wInv2, hTid2, j⟩
              icases hPureRet with %hretPair
              iapply own_bupd_intro
              iunfold SchA.fspec_sch, fspec_winv
              isplitl [wInv2]
              · iexact wInv2
              · isplitl [hTid2]
                · iexact hTid2
                · iexists sret
                  iexists svret
                  isplitl []
                  · ipure_intro
                    exact hretPair
                  · iexact j
      · isplitl []
        · ipure_intro
          rfl
        · iexact GRT
  cStepsS
  let ev_call : crisE.{g+1} «Σ» Any.t.{g+1} :=
    subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ») Any.t.{g+1}
      (callE.Call (fn_name SchHdr.spawn.{g})
        (Any.upcast (T := String × SAny.t.{g}) (fn, arg)))
  cases Hmsk_s_call :
      msk_s Any.t.{g+1} ev_call with
  | false =>
      cStepsS
      iintro %bad
      exact False.elim bad.down.down
  | true =>
      cStepsS
      cStepsT
      wcall [HIST] as (ret) HIST
      cStepsS
      cases Hmsk_s_take :
          (msk_s Any.t.{g+1}
              (subevent (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
                Any.t.{g+1} (coreE.Take Any.t.{g+1})) ||
            SB.msk_default Any.t.{g+1}
              (subevent (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
                Any.t.{g+1} (coreE.Take Any.t.{g+1}))) with
      | false =>
          cStepsS
          iintro %bad
          exact False.elim bad.down.down
      | true =>
          cStepsS
          iintro %vret
          cStepsS
          let Ppost : iProp «Σ» :=
            (SchA.spawn_spec (Γ := Γ) (α := α) (β := β) (τ := τ) sp_user).postcond
              (pre, Q) vret ret
          let ev_assume_src : crisE.{g+1} «Σ» EventUnit.{g+1} :=
            subevent (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ») EventUnit.{g+1}
              (agE.Assume Ppost)
          cases Hmsk_s_assume :
              msk_s EventUnit.{g+1} ev_assume_src with
          | false =>
              cStepsS
              iintro %bad
              exact False.elim bad.down.down
          | true =>
              cStepsS
              iintro ASM
              iunfold SchA.spawn_spec in ASM
              icases ASM with ⟨%tid, hPure, j⟩
              icases hPure with %hPair
              rcases hPair with ⟨hvret, hret⟩
              have HretDown : Any.downcast (T := SchNat.{g}) ret = some (ULift.up tid) := by
                rw [hret]
                exact Any.upcast_downcast (ULift.up tid : SchNat.{g})
              have HvretDown : Any.downcast (T := SchNat.{g}) vret = some (ULift.up tid) := by
                rw [hvret]
                exact Any.upcast_downcast (ULift.up tid : SchNat.{g})
              cStepsS
              rw [HvretDown]
              cStepsS
              rw [HretDown]
              cStepsT
              rw [Ha]
              cForcesT
              iframe
              cStepsT
              ihave HK := K $$ %tid
              iapply HK $$ HIST

syntax:max "𝒮@{" term "," term "," term "}" : term
macro_rules
  | `(𝒮@{ $fn, $arg, $fsp }) => `(spawn_f $fn $arg $fsp)

end Sch

end
end CRIS
