/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Prophecy.ProphecyHeader
public import CRIS.Library.Prophecy.ProphecyRA
public import CRIS.Library.Prophecy.ProphecyA
public import CRIS.Simulations.MSim.Tactics
public import CRIS.IrisCompat.Std.Streams
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Stream prophecy

Lean port of `library/prophecy/ProphecyStream.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

@[rocq_alias obs_stream]
def obs_stream {X : Type u} (obs_seq : Nat → X) : stream X where
  lookup n := obs_seq n

@[rocq_alias lookup_obs_stream]
theorem lookup_obs_stream {X : Type u} (obs_seq : Nat → X) (n : Nat) :
    obs_stream obs_seq !.! n = obs_seq n := rfl

@[rocq_alias stake_S]
theorem stake_S {X : Type u} (str : stream X) (n : Nat) :
    stake (n + 1) str = stake n str ++ [str !.! n] := by
  induction n generalizing str with
  | zero =>
      rfl
  | succ n IHn =>
      calc
        stake (n + 1 + 1) str =
            shead str :: stake (n + 1) (stail str) := rfl
        _ = shead str :: (stake n (stail str) ++ [(stail str) !.! n]) := by
          rw [IHn]
        _ = stake (n + 1) str ++ [str !.! (n + 1)] := by
          rfl

@[rocq_alias length_firstn]
theorem length_firstn {X : Type u} (obs_seq : Nat → X) (n : Nat) :
    (Prophecy.firstn obs_seq n).length = n := by
  induction n with
  | zero =>
      rfl
  | succ n IHn =>
      simp [Prophecy.firstn, IHn]

@[rocq_alias list_stream_app]
def list_stream_app {X : Type u} : List X → stream X → stream X
  | hd :: tl, str => scons hd (list_stream_app tl str)
  | [], str => str

@[rocq_alias list_stream_app_app]
theorem list_stream_app_app {X : Type u} (l1 l2 : List X) (str : stream X) :
    list_stream_app (l1 ++ l2) str = list_stream_app l1 (list_stream_app l2 str) := by
  induction l1 with
  | nil =>
      rfl
  | cons e1 l1 IHl1 =>
      apply stream_ext
      intro n
      cases n with
      | zero =>
          rfl
      | succ n =>
          exact congrArg (fun s : stream X => s !.! n) IHl1

@[rocq_alias list_stream_app_stake]
theorem list_stream_app_stake {X : Type u} (l : List X) (str : stream X) :
    stake l.length (list_stream_app l str) = l := by
  induction l with
  | nil =>
      rfl
  | cons x l IHl =>
      simp [list_stream_app, stake, shead, stail, scons, IHl]

@[rocq_alias lookup_list_stream_app_r]
theorem lookup_list_stream_app_r {X : Type u} (l : List X) (str : stream X) (n : Nat) :
    l.length ≤ n → list_stream_app l str !.! n = str !.! (n - l.length) := by
  induction l generalizing n str with
  | nil =>
      intro _Hlen
      rfl
  | cons e l IHl =>
      intro Hlen
      cases n with
      | zero =>
          simp at Hlen
      | succ n =>
          simp [list_stream_app, scons, slookupNotation, slookup]
          exact IHl str n (by simpa using Nat.succ_le_succ_iff.mp Hlen)

@[rocq_alias stream_prophecy]
def stream_prophecy (Obs : Type u) [Inhabited Obs] : Prophecy.t.{u} where
  Pro := stream Obs
  Obs := Obs
  consistent := fun l p => l.reverse = stake l.length p
  obs_default := inhabitant
  coverage := by
    intro obs_seq
    refine ⟨obs_stream obs_seq, ?_⟩
    intro i
    rw [length_firstn]
    induction i with
    | zero =>
        rfl
    | succ i IHi =>
        rw [Prophecy.firstn, Iris.Std.List.reverse_cons, stake_S, IHi,
          lookup_obs_stream]

@[rocq_alias stream_prophecy_consistent_head]
theorem stream_prophecy_consistent_head {X : Type u} [Inhabited X]
    (rs : List X) (str : stream X) (obs : X) :
    (stream_prophecy X).consistent (obs :: rs) (list_stream_app rs.reverse str) →
    shead str = obs := by
  intro Hconsistent
  dsimp [stream_prophecy] at Hconsistent
  have Hstake :
      stake (rs.length + 1) (list_stream_app rs.reverse str) =
        rs.reverse ++ [shead str] := by
    calc
      stake (rs.length + 1) (list_stream_app rs.reverse str) =
          stake rs.length (list_stream_app rs.reverse str) ++
            [list_stream_app rs.reverse str !.! rs.length] := by
        rw [stake_S]
      _ = rs.reverse ++ [list_stream_app rs.reverse str !.! rs.length] := by
        rw [show rs.length = rs.reverse.length by simp]
        rw [list_stream_app_stake]
      _ = rs.reverse ++ [str !.! (rs.length - rs.reverse.length)] := by
        rw [lookup_list_stream_app_r]
        simp
      _ = rs.reverse ++ [shead str] := by
        simp [slookupNotation, slookup, shead]
  have H :
      rs.reverse ++ [obs] = rs.reverse ++ [shead str] := by
    simpa [Iris.Std.List.reverse_cons, Hstake] using Hconsistent
  have Htail : [obs] = [shead str] := List.append_cancel_left H
  have Hobs : obs = shead str := by
    simpa using Htail
  exact Hobs.symm

@[rocq_alias list_stream_app_consume]
theorem list_stream_app_consume {X : Type u} (rs : List X) (str : stream X) (obs : X) :
    shead str = obs →
    list_stream_app (List.reverse (obs :: rs)) (stail str) = list_stream_app rs.reverse str := by
  intro Hhead
  rw [Iris.Std.List.reverse_cons, list_stream_app_app]
  have Hstream : list_stream_app [obs] (stail str) = str := by
    apply stream_ext
    intro n
    cases n with
    | zero =>
        exact Hhead.symm
    | succ n =>
        rfl
  rw [Hstream]

@[rocq_alias ProphResolveInst]
abbrev ProphResolveInst.{g} : Type (g+1) :=
  Sigma fun P : Prophecy.t.{g} => P.Pro × List P.Obs × P.Obs

section ProphecyStream

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [prophGS «Σ»]
variable {Obs : Type g} [Inhabited Obs]

@[rocq_alias stream_proph_inst]
def stream_proph_inst (str : stream Obs) (rs : List Obs) : ProphInst.{g} :=
  ⟨stream_prophecy Obs, (list_stream_app rs.reverse str, rs)⟩

@[rocq_alias stream_proph_resolve_arg]
def stream_proph_resolve_arg (str : stream Obs) (rs : List Obs) (obs : Obs) :
    ProphResolveInst.{g} :=
  ⟨stream_prophecy Obs, (list_stream_app rs.reverse str, rs, obs)⟩

@[rocq_alias stream_proph_resolved_inst]
def stream_proph_resolved_inst (str : stream Obs) (rs : List Obs) (obs : Obs) :
    ProphInst.{g} :=
  ⟨stream_prophecy Obs, (list_stream_app rs.reverse str, obs :: rs)⟩

@[rocq_alias stream_proph]
def stream_proph (id : Prophecy.ID.{g}) (str : stream Obs) : iProp «Σ» :=
  iprop(∃ rs : List Obs, proph («Σ» := «Σ») id (stream_proph_inst str rs))

section Syn

variable [SPropBi.synG τ α] [SPropiProp.synG Γ α] [SPropBi.semG τ α (iProp «Σ») β]
variable [SPropiProp.semG Γ α «Σ» β] [STτ.t.{g+1} τ]
variable [PG : prophGS Γ.toGRA]

@[rocq_alias syn_stream_proph]
def syn_stream_proph {n : level} (id : Prophecy.ID.{g})
    (str : ULift.{g+2,g+1} (ULift.{g+1,g} (stream Obs))) : GTerm.t α n :=
  SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
    (ST.type.baseT (ULift.{g+1,g} (List Obs)))
    (fun rs => syn_proph (Γ := Γ) (α := α) id
      (stream_proph_inst str.down.down rs.down.down))

@[rocq_alias stream_proph_red]
instance stream_proph_red {n : level} (id : Prophecy.ID.{g})
    (str : ULift.{g+2,g+1} (ULift.{g+1,g} (stream Obs))) :
    SLRed n (syn_stream_proph (Γ := Γ) (α := α) (τ := τ) id str)
      (let _ : prophGS «Σ» :=
        { toprophGpreS := subHG_proph PG.toprophGpreS
          proph_name := prophGS.proph_name Γ.toGRA }
       stream_proph («Σ» := «Σ») id str.down.down) where
  sl_red := by
    unfold syn_stream_proph stream_proph
    haveI hf : ∀ rs : ULift.{g+2,g+1} (ULift.{g+1,g} (List Obs)),
        SLRed n
          (syn_proph (Γ := Γ) (α := α) id
            (stream_proph_inst str.down.down rs.down.down))
          (let _ : prophGS «Σ» :=
            { toprophGpreS := subHG_proph PG.toprophGpreS
              proph_name := prophGS.proph_name Γ.toGRA }
           proph («Σ» := «Σ») id
             (stream_proph_inst str.down.down rs.down.down)) := by
      intro rs
      infer_instance
    have Hred :
        SLRed n
          (SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+2}))
            (ST.type.baseT (ULift.{g+1,g} (List Obs)))
            (fun rs => syn_proph (Γ := Γ) (α := α) id
              (stream_proph_inst str.down.down rs.down.down)))
          (BIBase.exists (fun rs : ULift.{g+2,g+1} (ULift.{g+1,g} (List Obs)) =>
            let _ : prophGS «Σ» :=
              { toprophGpreS := subHG_proph PG.toprophGpreS
                proph_name := prophGS.proph_name Γ.toGRA }
            proph («Σ» := «Σ») id
              (stream_proph_inst str.down.down rs.down.down))) := by
      exact SPropBi.exist_red_ST (τ' := τ) (α' := α) (PROP' := iProp «Σ») (β' := β)
        n (A := ST.type.baseT (ULift.{g+1,g} (List Obs)))
        (fun rs => syn_proph (Γ := Γ) (α := α) id
          (stream_proph_inst str.down.down rs.down.down))
        (fun rs =>
          let _ : prophGS «Σ» :=
            { toprophGpreS := subHG_proph PG.toprophGpreS
              proph_name := prophGS.proph_name Γ.toGRA }
          proph («Σ» := «Σ») id
            (stream_proph_inst str.down.down rs.down.down))
    exact Hred.sl_red.trans (by
      isplit
      · iintro H
        icases H as (rs) Hp
        iexists rs.down.down
        iexact Hp
      · iintro H
        icases H as (rs) Hp
        iexists (ULift.up (ULift.up rs))
        iexact Hp)

end Syn

attribute [local instance_reducible] stream_proph_inst stream_proph_resolved_inst
  stream_proph_resolve_arg stream_prophecy list_stream_app

@[rocq_alias stream_proph_new]
theorem stream_proph_new (id : Prophecy.ID.{g}) :
    ⊢@{iProp «Σ»} iprop((∃ p : stream Obs,
      proph («Σ» := «Σ») id (⟨stream_prophecy Obs, (p, [])⟩ : ProphInst.{g})) -∗
      ∃ str : stream Obs, stream_proph («Σ» := «Σ») id str) := by
  iintro H
  icases H as (p) Hp
  iexists p
  unfold stream_proph
  iexists ([] : List Obs)
  simp only [stream_proph_inst, List.reverse_nil, list_stream_app]
  iexact Hp

@[rocq_alias stream_proph_resolve]
theorem stream_proph_resolve (id : Prophecy.ID.{g}) (str : stream Obs)
    (rs : List Obs) (obs : Obs) :
    (stream_prophecy Obs).consistent (obs :: rs) (list_stream_app rs.reverse str) →
    ⊢@{iProp «Σ»} iprop(proph («Σ» := «Σ») id
      (stream_proph_resolved_inst str rs obs) -∗
      ⌜shead str = obs⌝ ∗ stream_proph («Σ» := «Σ») id (stail str)) := by
  intro Hconsistent
  iintro Hp
  have Hhead := stream_prophecy_consistent_head rs str obs Hconsistent
  isplit
  · ipure_intro
    exact Hhead
  · unfold stream_proph
    iexists (obs :: rs)
    unfold stream_proph_inst stream_proph_resolved_inst
    rw [list_stream_app_consume rs str obs Hhead]
    iexact Hp

@[rocq_alias stream_proph_resolve_open]
theorem stream_proph_resolve_open (id : Prophecy.ID.{g}) (str : stream Obs) (obs : Obs) :
    ⊢@{iProp «Σ»} iprop(stream_proph («Σ» := «Σ») id str -∗
      ∃ rs : List Obs,
      proph («Σ» := «Σ») id (stream_proph_inst str rs) ∗
      (∀ (Hconsistent : (stream_prophecy Obs).consistent
          (obs :: rs) (list_stream_app rs.reverse str)),
        proph («Σ» := «Σ») id (stream_proph_resolved_inst str rs obs) -∗
        ⌜shead str = obs⌝ ∗ stream_proph («Σ» := «Σ») id (stail str))) := by
  iintro Hproph
  iunfold stream_proph in Hproph
  icases Hproph as (rs) Hp
  iexists rs
  isplitl [Hp]
  · iexact Hp
  · iintro %Hconsistent
    iintro Hp
    iapply (stream_proph_resolve (id := id) (str := str) (rs := rs) (obs := obs)
      Hconsistent)
    iexact Hp

end ProphecyStream

section ProphecyStreamWSim

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [prophGS «Σ»]
variable [stateGS «Σ»]
variable {Obs : Type g} [Inhabited Obs]

variable (fl_s fl_t : GMap fname (Option (fbody.{g+1} «Σ»)))
variable (Ist : iProp «Σ»)
variable (R_s : Type rs) (R_t : Type rt)
variable (RR : retr_type.{g+1,rs,rt} «Σ» R_s R_t)
variable (ps pt : Bool)
variable (mn : String) (sp : specmap.{g+1} «Σ»)

local instance (priority := default + 20) cProgNormT_sandbox_core_take_bind
    (msk : emask.{g+1} «Σ») {R : Type r} (X : Type (g+2))
    (ktr : X → itree (crisE.{g+1} «Σ») R)
    [CMaskPass msk
      (subevent (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X (coreE.Take X))] :
    CProgNormT
      (SB.sandbox msk
        (ITree.bind
          (trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X (coreE.Take X))
          ktr))
      (msim_take_tgt (X := X) (fun x => SB.sandbox msk (ktr x))) where
  eq := by
    unfold msim_take_tgt
    rw [SBRed.bind]
    have hpass :
        SB.sandbox msk
            (trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X (coreE.Take X)) =
          trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X (coreE.Take X) :=
      CProgNormT.eq
    rw [hpass]

local instance (priority := default + 30) cProgNormT_sandbox_takeFSpec_bind
    (msk : emask.{g+1} «Σ») {R : Type r} (fsp : fspec_rel.{g+1} «Σ»)
    (ktr : FSpec.{g+1} «Σ» fsp → itree (crisE.{g+1} «Σ») R)
    [CMaskPass msk
      (subevent (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
        (FSpec.{g+1} «Σ» fsp) (coreE.Take (FSpec.{g+1} «Σ» fsp)))] :
    CProgNormT
      (SB.sandbox msk (ITree.bind (SModTr.takeFSpec («Σ» := «Σ») fsp) ktr))
      (msim_take_tgt (X := FSpec.{g+1} «Σ» fsp)
        (fun x => SB.sandbox msk (ktr x))) where
  eq := by
    unfold SModTr.takeFSpec
    exact CProgNormT.eq

local instance (priority := default + 30) cProgNormT_sandbox_takeAny_bind
    (msk : emask.{g+1} «Σ») {R : Type r}
    (ktr : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R)
    [CMaskPass msk
      (subevent (E := coreE.{g+1}) (F := crisE.{g+1} «Σ»)
        Any.t.{g+1} (coreE.Take Any.t.{g+1}))] :
    CProgNormT
      (SB.sandbox msk (ITree.bind (SModTr.takeAny («Σ» := «Σ»)) ktr))
      (msim_take_tgt (X := Any.t.{g+1}) (fun x => SB.sandbox msk (ktr x))) where
  eq := by
    unfold SModTr.takeAny
    exact CProgNormT.eq

@[rocq_alias wsim_stream_proph_new]
theorem wsim_stream_proph_new (id : Prophecy.ID.{g})
    (k_s : itree (crisE.{g+1} «Σ») R_s)
    (k_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R_t)
    (E1 E2 : CoPset) (grel : isim_rel.{g+1,rs,rt} «Σ») :
    PartialMap.get? fl_t (fname.funid (fn_name (Prophecy.«new».{g} mn))) =
      some (some (SB.sandbox_body
        (ProphecyA.mask («Σ» := «Σ»),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
            (fsp_some (ProphecyA.new_spec («Σ» := «Σ»)), fbody_trivial)))) →
    img_msk (ProphecyA.mask («Σ» := «Σ»)) →
    ⊢@{iProp «Σ»} iprop(free_id («Σ» := «Σ») (fun id' => id' = id) -∗
      (∀ (str : stream Obs), stream_proph («Σ» := «Σ») id str -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2) grel R_s R_t
          RR ps true k_s
          (k_t (((ULift.up () : ULift.{g+1,0} Unit)↑) : Any.t.{g+1}))) -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2) grel R_s R_t
        RR ps pt k_s
        (ret <- trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
          Any.t.{g+1}
          (callE.Call (fn_name (Prophecy.«new».{g} mn)) (id↑ : Any.t.{g+1})) ;;
          k_t ret)) := by
  intro Hfind Hmsk
  iintro Hfree
  iintro K
  letI cMaskPassTake :
      (X : Type (g+2)) →
        CMaskPass (ProphecyA.mask («Σ» := «Σ»))
          (subevent (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X
            (coreE.Take X)) := fun X =>
    { eq := by
        rcases Hmsk with ⟨Htake, _⟩
        simp [Htake X] }
  letI cMaskPassAssume :
      (P : iProp «Σ») →
        CMaskPass (ProphecyA.mask («Σ» := «Σ»))
          (subevent (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ»)
            EventUnit.{g+1} (agE.Assume P)) := fun P =>
    { eq := by
        rcases Hmsk with ⟨_, _, Hassume, _⟩
        simp [Hassume P] }
  have hFspNorm : COptionNorm
      (fsp_some (fspec_to_rel (ProphecyA.new_spec («Σ» := «Σ»))))
      (some (fspec_to_rel (ProphecyA.new_spec («Σ» := «Σ»)))) := ⟨rfl⟩
  letI : COptionNorm
      (fsp_some (fspec_to_rel (ProphecyA.new_spec («Σ» := «Σ»))))
      (some (fspec_to_rel (ProphecyA.new_spec («Σ» := «Σ»)))) := hFspNorm
  cInlineT
  cForceT (id, stream_prophecy Obs)
  cForceT (id↑ : Any.t.{g+1})
  cForcesT
  isplitl [Hfree]
  · unfold ProphecyA.new_spec fspec_simple fspec_mk
    dsimp
    isplitl []
    · ipure_intro
      rfl
    · isplitl []
      · ipure_intro
        rfl
      · iexact Hfree
  cStepsT
  iintro %vret
  cStepsT
  iintro %ret
  cStepsT
  iintro Hpost
  iunfold ProphecyA.new_spec, fspec_simple, fspec_mk in Hpost
  icases Hpost with ⟨HretEq, Hpost⟩
  isimpl in Hpost
  icases Hpost as (p) Hpost
  icases Hpost with ⟨Hunit, Hproph⟩
  ipure HretEq
  ipure Hunit
  have HretUnit :
      ret = (((ULift.up () : ULift.{g+1,0} Unit)↑) : Any.t.{g+1}) := by
    exact HretEq.symm.trans Hunit
  rw [HretUnit]
  cStepsT
  ihave Hfresh : (∃ str : stream Obs, stream_proph («Σ» := «Σ») id str) $$ [Hproph]
  · iapply stream_proph_new
    iexists p
    iexact Hproph
  icases Hfresh as (str) Hstream
  iapply K
  iexact Hstream

@[rocq_alias wsim_stream_proph_resolve]
theorem wsim_stream_proph_resolve (id : Prophecy.ID.{g}) (str : stream Obs) (obs : Obs)
    (k_s : itree (crisE.{g+1} «Σ») R_s)
    (k_t : Any.t.{g+1} → itree (crisE.{g+1} «Σ») R_t)
    (E1 E2 : CoPset) (grel : isim_rel.{g+1,rs,rt} «Σ») :
    PartialMap.get? fl_t (fname.funid (fn_name (Prophecy.resolve.{g} mn))) =
      some (some (SB.sandbox_body
        (ProphecyA.mask («Σ» := «Σ»),
          SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp
            (fsp_some (ProphecyA.resolve_spec («Σ» := «Σ»)), fbody_trivial)))) →
    img_msk (ProphecyA.mask («Σ» := «Σ»)) →
    ⊢@{iProp «Σ»} iprop(stream_proph («Σ» := «Σ») id str -∗
      (⌜shead str = obs⌝ -∗ stream_proph («Σ» := «Σ») id (stail str) -∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2) grel R_s R_t
          RR ps true k_s
          (k_t (((ULift.up () : ULift.{g+1,0} Unit)↑) : Any.t.{g+1}))) -∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2) grel R_s R_t
        RR ps pt k_s
        (ret <- trigger (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
          Any.t.{g+1}
          (callE.Call (fn_name (Prophecy.resolve.{g} mn))
            ((((id, (obs↑↑)) : Prophecy.ID.{g} × SAny.t.{g})↑) : Any.t.{g+1})) ;;
          k_t ret)) := by
  intro Hfind Hmsk
  iintro Hproph
  iintro K
  letI cMaskPassTake :
      (X : Type (g+2)) →
        CMaskPass (ProphecyA.mask («Σ» := «Σ»))
          (subevent (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X
            (coreE.Take X)) := fun X =>
    { eq := by
        rcases Hmsk with ⟨Htake, _⟩
        simp [Htake X] }
  letI cMaskPassAssume :
      (P : iProp «Σ») →
        CMaskPass (ProphecyA.mask («Σ» := «Σ»))
          (subevent (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ»)
            EventUnit.{g+1} (agE.Assume P)) := fun P =>
    { eq := by
        rcases Hmsk with ⟨_, _, Hassume, _⟩
        simp [Hassume P] }
  ihave Hopen := stream_proph_resolve_open (id := id) (str := str) (obs := obs) $$ Hproph
  icases Hopen as (rs) Hopen
  icases Hopen with ⟨Hp, Hclose⟩
  have hFspNorm : COptionNorm
      (fsp_some (fspec_to_rel (ProphecyA.resolve_spec («Σ» := «Σ»))))
      (some (fspec_to_rel (ProphecyA.resolve_spec («Σ» := «Σ»)))) := ⟨rfl⟩
  letI : COptionNorm
      (fsp_some (fspec_to_rel (ProphecyA.resolve_spec («Σ» := «Σ»))))
      (some (fspec_to_rel (ProphecyA.resolve_spec («Σ» := «Σ»)))) := hFspNorm
  cInlineT
  cForceT (id, stream_proph_resolve_arg str rs obs)
  cForceT ((((id, (obs↑↑)) : Prophecy.ID.{g} × SAny.t.{g})↑) : Any.t.{g+1})
  cForcesT
  isplitl [Hp]
  · unfold ProphecyA.resolve_spec stream_proph_resolve_arg stream_proph_inst
      fspec_simple fspec_mk
    dsimp
    isplitl []
    · ipure_intro
      rfl
    · isplitl []
      · ipure_intro
        rfl
      · iexact Hp
  cStepsT
  iintro %vret
  cStepsT
  iintro %ret
  cStepsT
  iintro Hpost
  iunfold ProphecyA.resolve_spec, fspec_simple, fspec_mk in Hpost
  icases Hpost with ⟨HretEq, Hpost⟩
  isimpl in Hpost
  icases Hpost with ⟨Hpure, Hp⟩
  ipure HretEq
  ipure Hpure
  rcases Hpure with ⟨Hret, Hconsistent⟩
  have HretUnit :
      ret = (((ULift.up () : ULift.{g+1,0} Unit)↑) : Any.t.{g+1}) := by
    exact HretEq.symm.trans Hret
  rw [HretUnit]
  cStepsT
  simp only [stream_proph_resolve_arg, stream_proph_resolved_inst]
  ihave Hresolved := Hclose $$ %Hconsistent Hp
  icases Hresolved with ⟨Hhead, Hproph⟩
  ipure Hhead
  iapply K
  · ipure_intro
    exact Hhead
  · iexact Hproph

end ProphecyStreamWSim

end

end CRIS
