/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.ProofMode.CProofMode
public import ClightPlus.Mem.IA.ClightPlusMemIAproofHeader
public import ClightPlus.Mem.ClightPlusMemHeader
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # ClightPlus initialization simulation

Lean port of `proofmode/ClightInit.v`.
-/

namespace ClightPlus

open CRIS itreeS
open Iris BI Iris.Std Iris.ProofMode
open Ctypes Clight
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false
set_option linter.style.nameCheck false
set_option linter.iris.style.nameCheck false
set_option maxHeartbeats 10000000

noncomputable section

@[rocq_alias is_closed_prog]
def is_closed_prog (prog : Clight.program) : Prop :=
  ∃ fd : Clight.function,
    (prog.prog_main, Gfun (Ctypes.fundef.Internal fd)) ∈ prog.prog_defs ∧
    def_filter (prog.prog_main, Gfun (Ctypes.fundef.Internal fd)) = true ∧
    Clight.type_of_function fd =
      Ctypes.Tfunction Ctypes.Tnil Ctypes.type_int32s cc_default

@[rocq_alias closed_prog_wf]
theorem closed_prog_wf (prog : Clight.program)
    (CLOSED : is_closed_prog prog) :
    ∃ fd : Clight.function,
      (Clightdefs.string_of_ident prog.prog_main,
        ((Gfun (F := Clight.fundef) (V := Ctypes.type)
          (Ctypes.fundef.Internal fd))↑ : Any.t.{0})) ∈ get_genv prog ∧
      Clight.type_of_function fd =
        Ctypes.Tfunction Ctypes.Tnil Ctypes.type_int32s cc_default := by
  rcases CLOSED with ⟨fd, IN, _FILTER, TYP⟩
  refine ⟨fd, ?_, TYP⟩
  unfold get_genv
  rw [List.mem_map]
  exact ⟨(prog.prog_main, Gfun (Ctypes.fundef.Internal fd)), IN, rfl⟩

namespace InitA

section SMOD

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

variable (prog : Clight.program)
variable (genv : GEnv.t.{0})
variable (main_spec : fspec.{0} «Σ»)

@[rocq_alias InitA.init_body]
def init_body : List val → itree (crisE.{0} «Σ») val :=
  fun _ =>
    ccallU
      (fnsig (Clightdefs.string_of_ident prog.prog_main)
        (fntyp (List val) val)) ([] : List val)

@[rocq_alias InitA.init_spec]
def init_spec : fspec.{0} «Σ» :=
  fspec_mk
    (fun m _ _ =>
      iprop(
        uninit ((1 : Iris.Std.Qp) / 2) ∗
        ((genv_permissions (get_public prog) genv genv Pos.P1 ∗
            (Vnullptr ≃[m_null] Vnullptr)) ==∗
          main_spec.precond m
            ((([] : List val)↑) : Any.t.{0})
            ((([] : List val)↑) : Any.t.{0})) ∗
        (∀ vret ret, main_spec.postcond m vret ret ==∗
          ⌜∃ r : int,
            ret = (((Vint r : val)↑) : Any.t.{0}) ∧ vret = ret⌝)))
    (fun _ vret ret => iprop(⌜vret = ret⌝))

@[rocq_alias InitA.fnsems]
def fnsems : fnsemmap.{0} «Σ» :=
  PartialMap.singleton fname.entry
    (some
      (msk_scp [] msk_true,
        (fsp_some (init_spec («Σ» := «Σ») prog genv main_spec),
          cfunU (E := crisE.{0} «Σ») (fntyp (List val) val)
            (init_body («Σ» := «Σ») prog))))

@[rocq_alias InitA.Mod]
def Mod : SMod.t.{0} «Σ» :=
  { scopes := []
    fnsems := fnsems («Σ» := «Σ») prog genv main_spec
    initial_st := ∅
    sorted_scopes := List.Pairwise.nil
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      cases hlookup : PartialMap.get?
          (fnsems («Σ» := «Σ») prog genv main_spec) fno with
      | none => simp [hlookup] at hx
      | some opt =>
          cases opt with
          | none => simp [hlookup] at hx
          | some y =>
              simp [hlookup] at hx
              subst x
              unfold fnsems at hlookup
              rw [Iris.Std.lookup_singleton_Some] at hlookup
              rcases hlookup with ⟨_, hy⟩
              injection hy with hy
              subst y
              constructor
              · intro k v hmaskEvent
                simp [msk_scp] at hmaskEvent
                exact (of_decide_eq_true hmaskEvent).elim
              · intro k hmaskEvent
                simp [msk_scp] at hmaskEvent
                exact (of_decide_eq_true hmaskEvent).elim
    well_scoped_init := by
      intro k hk
      change (PartialMap.get? (∅ : initMap.{0}) k).isSome = true at hk
      rw [Iris.Std.lookup_empty] at hk
      cases hk
    nodup_init := by
      intro _
      exact Iris.Std.map_Forall_empty _ }

@[rocq_alias InitA.t]
def t (sp : specmap.{0} «Σ») : CRIS.Mod.t.{0} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) sp
    (Mod («Σ» := «Σ») prog genv main_spec)

end SMOD

end InitA

namespace InitIA

section InitIA

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

variable (prog : Clight.program)
variable (prog_closed : is_closed_prog prog)

@[rocq_alias InitIA.Ist]
def Ist (_STATE : stateGS «Σ») : iProp «Σ» := iprop(emp)

variable (sp_mem : specmap.{0} «Σ»)
variable (sp_init : specmap.{0} «Σ»)
variable (main_spec : fspec.{0} «Σ»)

variable (find_main_spec :
  PartialMap.get? sp_init.1
      (fname.funid (Clightdefs.string_of_ident prog.prog_main)) =
    fsp_some (main_spec : fspec_rel.{0} «Σ»))

local notation "AMod" => fun genv =>
  InitA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
      prog genv main_spec sp_init ★
    MemA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
      genv sp_mem

local notation "CMod" => fun genv =>
  InitI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) prog genv ★
    MemA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
      genv sp_mem

/- Current CRIS represents the baseline's binary
`IstProd (IstSB [] Ist) IstEq` as a unary invariant over the combined state. -/
local notation "IstFull" => fun genv STATE =>
  iprop(Ist («Σ» := «Σ») STATE ∗
    IstEq (MemA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
      genv sp_mem) STATE)

set_option linter.unusedTactic false in
include prog_closed find_main_spec in
@[rocq_alias InitIA.simF__init]
theorem simF__init (genv : GEnv.t.{0})
    (WF : GEnv.wf genv)
    (INCL : List.Subset (get_genv prog) genv) :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      contextuality.open (AMod genv) (CMod genv) (IstFull genv)
        fname.entry := by
  let fsInitA : fbody.{0} «Σ» :=
    SB.sandbox_body
      (msk_scp [] msk_true,
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_init
          (fsp_some (InitA.init_spec («Σ» := «Σ») prog genv main_spec),
            cfunU (E := crisE.{0} «Σ») (fntyp (List val) val)
              (InitA.init_body («Σ» := «Σ») prog)))
  let ftInitI : fbody.{0} «Σ» :=
    SB.sandbox_body
      (msk_real (msk_scp [] msk_true),
        SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β)
          (∅ : specmap.{0} «Σ») (none, InitI.Init_fun prog genv))
  refine cStart_sim_fun_intro (fs := fsInitA) (ft := ftInitI) ?_ ?_ ?_
  · intro WFS _WFT
    apply sandbox_fnsemmap_lookup_add_l WFS
    simp [fsInitA, InitA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
      InitA.Mod, InitA.fnsems, SMod.fnsem_to_mod, sandbox_fnsemmap_lookup,
      cStart_lookup_extTreeMap_map, Iris.Std.lookup_singleton]
  · intro _WFS WFT
    apply sandbox_fnsemmap_lookup_add_l WFT
    simp [ftInitI, InitI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
      InitI.Mod, SMod.fnsem_to_mod, sandbox_fnsemmap_lookup,
      cStart_lookup_extTreeMap_map,
      Iris.Std.lookup_singleton]
  · intro STATE _WFS _WFT
    dsimp only [fsInitA, ftInitI]
    _cStart_fun_body
    rename_i arg
    cNormS
    iapply wsim_take_src_fspec
    iintro %m
    cNormS
    iapply wsim_take_src
    iintro %varg
    cNormS
    iapply wsim_assume_src
    iintro ASM
    iunfold InitA.init_spec, fspec_mk in ASM
    icases ASM with ⟨UNINIT, PRE, POST⟩
    rcases closed_prog_wf prog prog_closed with ⟨fd, IN, TYP⟩
    cases hargs : Any.downcast (T := List val) varg with
    | none =>
        cNormS
        iapply wsim_take_src
        iintro %hfalse
        exact hfalse.down.down.elim
    | some args =>
        cNormS
        unfold InitA.init_body
        cNormS
        simp only [fn_name, fnsig]
        rw [find_main_spec]
        cNormS
        cStepsS
        cNormS
        ieval (change _ ⊢ wsim (Γ := Γ) (β := β) _ _ _ _ _ _ _ _ _ _ (msim_choose_src (X := FSpec «Σ» (fspec_to_rel main_spec)) _) _)
        iapply wsim_choose_src_fspec (fsp := main_spec)
        iexists m
        cNormS
        cNormS
        iapply wsim_choose_src
        iexists ((([] : List val)↑) : Any.t.{0})
        cNormS
        unfold InitI.Init_fun
        cases hfind : (CEnv.load_genvenv genv).id2blk
            (Clightdefs.string_of_ident prog.prog_main) with
        | none =>
            exfalso
            exact genv_incl_false genv
              (Clightdefs.string_of_ident prog.prog_main)
              (((Gfun (F := Clight.fundef) (V := Ctypes.type)
                (Ctypes.fundef.Internal fd))↑) : Any.t.{0})
              WF hfind (INCL IN)
        | some i =>
            have hgd := genv_incl_gd (get_genv prog) genv
              (Clightdefs.string_of_ident prog.prog_main) i
              (((Gfun (F := Clight.fundef) (V := Ctypes.type)
                (Ctypes.fundef.Internal fd))↑) : Any.t.{0})
              WF INCL hfind IN
            cStepsT
            rw [hgd]
            cSimpl
            cStepsT
            cNormT
            simp only [type_of_fundef, TYP, ite_eq_left]
            cStepsT
            have hEmptySp :
                (∅ : specmap.{0} «Σ»).1 =
                  (∅ : GMap fname (fspec_rel.{0} «Σ»)) := by
              rfl
            rw [hEmptySp, Iris.Std.lookup_empty]
            cNormT
            let fMemA : fbody.{0} «Σ» :=
              SB.sandbox_body
                (msk_scp MemA.scopes msk_true,
                  SModTr.trans_fnsem (Γ := Γ) (α := α) (β := β) sp_mem
                    (fsp_some (MemA.init_mem_spec («Σ» := «Σ») genv),
                      fbody_trivial))
            have hLookupMemA :
                PartialMap.get?
                    (sandbox_fnsemmap
                      (Mod.fnsems
                        (InitI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                            (τ := τ) prog genv ★
                          MemA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                            (τ := τ) genv sp_mem)))
                    (fname.funid (fn_name MemName.init_mem)) =
                  some (some fMemA) := by
              apply sandbox_fnsemmap_lookup_add_r _WFT
              simp [fMemA, MemA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
                MemA.Mod, MemA.fnsems_mema, SMod.fnsem_to_mod,
                sandbox_fnsemmap_lookup, cStart_lookup_extTreeMap_map]
              refine ⟨msk_scp MemA.scopes msk_true,
                fsp_some (MemA.init_mem_spec («Σ» := «Σ») genv),
                fbody_trivial, ?_, rfl⟩
              rw [Iris.Std.LawfulPartialMap.ofList_cons,
                Iris.Std.lookup_insert]
            iapply (wsim_inline_tgt (f_t := fMemA) (FIND := hLookupMemA))
            dsimp only [fMemA, SB.sandbox_body, SModTr.trans_fnsem,
              SModTr.HoareFun, fsp_some]
            cNormT
            cNormT
            iapply (wsim_take_tgt_fspec
              (fsp := MemA.init_mem_spec («Σ» := «Σ») genv))
            iexists (get_public prog)
            cNormT
            cNormT
            iapply wsim_take_tgt
            iexists (((get_public prog)↑) : Any.t.{0})
            cNormT
            cNormT
            cNormT
            iapply wsim_assume_tgt
            isplitl [UNINIT]
            · iunfold MemA.init_mem_spec, fspec_simple, fspec_mk
              isplitl []
              · ipure_intro
                rfl
              · isplitl []
                · ipure_intro
                  exact And.intro rfl WF
                · iexact UNINIT
            · cNormT
              iapply wsim_choose_tgt
              iintro %vret
              cStepsT
              iintro %ret
              cStepsT
              iintro GRT
              iunfold MemA.init_mem_spec, fspec_simple, fspec_mk in GRT
              icases GRT with ⟨%Hvret, GRT⟩
              icases GRT with ⟨%Hvunit, GPERM, NULL⟩
              ihave INITRES :
                  iprop(genv_permissions (get_public prog) genv genv Pos.P1 ∗
                    (Vnullptr ≃[m_null] Vnullptr)) $$ [GPERM NULL]
              · iframe
              ispecialize PRE $$ INITRES
              imod PRE with PRE
              rw [← Hvret, Hvunit]
              iapply wsim_guarantee_src
              isplitl [PRE]
              · iexact PRE
              · cNormS
                cStepsT
                rw [hEmptySp, Iris.Std.lookup_empty]
                cNormT
                cNormS
                irename: iprop(Ist STATE ∗ IstEq _ STATE) => EQ
                simp only [fn_name, fnsig]
                cCall [EQ] as (mainret) EQ
                iapply wsim_take_src
                iintro %mainvret
                cNormS
                iapply wsim_assume_src
                iintro ASM
                imod POST $$ %mainvret %mainret ASM with ⟨POST, %Hmainvret⟩
                icases POST with ⟨%x, %Hmainret⟩
                rw [Hmainvret, Hmainret]
                rw [Any.upcast_downcast (Vint x : val)]
                cNormS
                cNormT
                cNormS
                unfold InitI.is_int
                cNormT
                iapply wsim_choose_src
                iexists ((Vint x : val)↑ : Any.t)
                cNormS
                iapply wsim_guarantee_src
                isplitl []
                · iunfold InitA.init_spec, fspec_mk
                  ipure_intro
                  rfl
                · cNormS
                  iapply wsim_ret
                  iunfold ist_with_eq
                  isplitl []
                  · ipure_intro
                    rfl
                  · iexact EQ

include prog_closed find_main_spec in
@[rocq_alias InitIA.sim]
theorem sim (genv : GEnv.t.{0})
    (WF : GEnv.wf genv)
    (INCL : List.Subset (get_genv prog) genv) :
    ⊢@{iProp «Σ»} ISim.t (Γ := Γ) (α := α) (β := β)
      contextuality.open (AMod genv) (CMod genv) (IstFull genv) := by
  iapply (ISim_reflR contextuality.open
    (InitA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
      prog genv main_spec sp_init)
    (InitI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) prog genv)
    (MemA.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
      genv sp_mem)
    (Ist («Σ» := «Σ»)))
  · _cStart_init_ist
    iunfold Ist
    iemp_intro
  · iunfold ISim.sim_funs
    iintro %Hwf
    isplitl []
    · ipure_intro
      constructor
      · _cStart_mod_nodup
      · _cStart_mod_dom
    · iintro %fn %Hfn
      rw [Iris.Std.elem_of_dom] at Hfn
      simp [InitA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
        InitA.Mod, InitA.fnsems, cStart_lookup_extTreeMap_map] at Hfn
      by_cases h : fname.entry = fn
      · subst fn
        exact simF__init (prog := prog) (prog_closed := prog_closed)
          (sp_mem := sp_mem) (sp_init := sp_init) (main_spec := main_spec)
          (find_main_spec := find_main_spec) genv WF INCL
      · rw [Iris.Std.lookup_singleton_ne h] at Hfn
        simp at Hfn

end InitIA

end InitIA

end

end ClightPlus
