/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Simulations.MSim.ISim
public import CRIS.Modules.SMod
public import CRIS.Modules.SModTr
public import CRIS.IrisCompat.Std.SetSolver
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # World-invariant module simulation

Lean port of `theories/simulations/msim/WSim.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations
open scoped Iris.Algebra

set_option linter.unusedVariables false

section «WP»

universe ug

variable {Γ : HRA.{ug+1}}
variable {«Σ» : GRA.{ug+1}}
variable {α : GAT.t.{ug+1}} {β : GATIntp.t (iProp «Σ») α}
variable {τ : TypG.t.{ug+1}}
variable [_S : subHG Γ «Σ»] [_I : invGS Γ «Σ» α]
variable [crisG0 : crisG Γ «Σ» α β τ]

/-- Typeclass definition to streamline assume/guarantee processing. -/
@[rocq_alias «WP»]
class «WP» (P : iProp «Σ») where
  space : CoPset
  remainder : iProp «Σ»
  iff : P ⊣⊢ iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    (space, space) ∗ remainder)

@[rocq_alias mk_WP]
abbrev mk_WP {P : iProp «Σ»} (WP_space : CoPset) (WP_remainder : iProp «Σ»)
    (WP_iff : P ⊣⊢ iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (WP_space, WP_space) ∗ WP_remainder)) :
    «WP» (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) P where
  space := WP_space
  remainder := WP_remainder
  iff := WP_iff

@[rocq_alias WP_space]
abbrev WP_space {P : iProp «Σ»}
    [i : «WP» (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) P] : CoPset :=
  i.space

@[rocq_alias WP_remainder]
abbrev WP_remainder {P : iProp «Σ»}
    [i : «WP» (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) P] : iProp «Σ» :=
  i.remainder

@[rocq_alias WP_iff]
theorem WP_iff {P : iProp «Σ»}
    [i : «WP» (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) P] :
    P ⊣⊢ iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P),
       WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P)) ∗
      WP_remainder (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P)) :=
  i.iff

@[rocq_alias WP_refl]
instance WP_refl (E : CoPset) :
    «WP» (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (E, E)) where
  space := E
  remainder := iprop(True)
  iff := by
    isplit
    · iintro H
      isplitl [H]
      · iexact H
      · ipure_intro
        trivial
    · iintro ⟨H, _⟩
      iexact H

@[rocq_alias fspec_winv_precond]
instance fspec_winv_precond (fsp : fspec.{ug} «Σ») (E : CoPset)
    (m : fsp.«meta») (arg varg : Any.t.{ug}) :
    «WP» (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      ((fspec_winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) E fsp).precond
        m arg varg) where
  space := E
  remainder := fsp.precond m arg varg
  iff := by
    unfold fspec_winv fspec_mk
    isplit <;> iintro H <;> iexact H

@[rocq_alias fspec_winv_postcond]
instance fspec_winv_postcond (fsp : fspec.{ug} «Σ») (E : CoPset)
    (m : fsp.«meta») (arg varg : Any.t.{ug}) :
    «WP» (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      ((fspec_winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) E fsp).postcond
        m arg varg) where
  space := E
  remainder := fsp.postcond m arg varg
  iff := by
    unfold fspec_winv fspec_mk
    isplit <;> iintro H <;> iexact H

end «WP»

section WSIM_DEFINITION

universe ug rs rt

variable {Γ : HRA.{ug+1}}
variable {«Σ» : GRA.{ug+1}}
variable {α : GAT.t.{ug+1}} {β : GATIntp.t (iProp «Σ») α}
variable [_S : subHG Γ «Σ»] [_I : invGS Γ «Σ» α]
variable [STATE : stateGS «Σ»]

@[rocq_alias WSim.rel]
abbrev rel := isim_rel.{ug,rs,rt} «Σ»

@[reducible, rocq_alias wsim_def]
noncomputable def wsim_def
    (fl_s fl_t : GMap fname (Option (fbody.{ug} «Σ»)))
    (Ist : iProp «Σ») (Ep : CoPset × CoPset)
    (g : rel.{ug,rs,rt} («Σ» := «Σ»))
    (R_s : Type rs) (R_t : Type rt)
    (RR : retr_type.{ug,rs,rt} «Σ» R_s R_t)
    (ps pt : Bool)
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) : iProp «Σ» :=
  iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) Ep -∗
    isim (ctx := contextuality.open) (fl_src := fl_s) (fl_tgt := fl_t)
      (Ist := Ist) g RR ps pt i_s i_t)

@[rocq_alias wsim_aux]
noncomputable opaque wsim_aux : Iris.Std.Seal (@wsim_def) :=
  ⟨@wsim_def, rfl⟩

@[rocq_alias wsim]
noncomputable def wsim :=
  @Iris.Std.«unseal» _ (@wsim_def) wsim_aux

@[rocq_alias wsim_eq]
theorem wsim_eq : @wsim = @wsim_def :=
  Iris.Std.seal_eq wsim_aux

end WSIM_DEFINITION

section WSIM

universe ug rs rt u

variable {Γ : HRA.{ug+1}}
variable {«Σ» : GRA.{ug+1}}
variable {α : GAT.t.{ug+1}} {β : GATIntp.t (iProp «Σ») α}
variable {τ : TypG.t.{ug+1}}
variable [_S : subHG Γ «Σ»] [_I : invGS Γ «Σ» α]
variable [crisG0 : crisG Γ «Σ» α β τ]
variable [STATE : stateGS «Σ»]

variable (fl_s fl_t : GMap fname (Option (fbody.{ug} «Σ»)))
variable (Ist : iProp «Σ»)
variable (R_s : Type rs) (R_t : Type rt)

local notation "sim" Ep:arg g:arg RR:arg ps:arg pt:arg i_s:arg i_t:arg =>
  wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt i_s i_t

variable (Ep : CoPset × CoPset)
variable (g : isim_rel.{ug,rs,rt} «Σ»)
variable (RR : retr_type.{ug,rs,rt} «Σ» R_s R_t)
variable (ps pt : Bool)

@[rocq_alias wsim_ret]
theorem wsim_ret (rs : R_s) (rt : R_t) :
    RR rs rt ⊢ sim Ep g RR ps pt
      (Ret (E := crisE.{ug} «Σ») rs) (Ret (E := crisE.{ug} «Σ») rt) := by
  rw [wsim_eq]
  iintro HRR _
  iapply isim_ret
  iexact HRR

@[rocq_alias wsim_call]
theorem wsim_call (fn : String) (arg : Any.t.{ug})
    (k_s : Any.t.{ug} → itree (crisE.{ug} «Σ») R_s)
    (k_t : Any.t.{ug} → itree (crisE.{ug} «Σ») R_t) :
    iprop(Ist ∗ (∀ ret, Ist -∗ sim Ep g RR true true (k_s ret) (k_t ret))) ⊢
    sim Ep g RR ps pt
      (msim_call_src (fn := fn) (varg := arg) k_s)
      (msim_call_tgt (fn := fn) (varg := arg) k_t) := by
  rw [wsim_eq]
  iintro ⟨HIST, HCONT⟩ Hwinv
  iapply isim_call
  isplitl [HIST]
  · iexact HIST
  · iintro %ret HIST
    ispecialize HCONT $$ %ret
    iapply HCONT $$ HIST Hwinv

@[rocq_alias wsim_io]
theorem wsim_io (fn : String) (I O : Type (ug+1)) (arg : I)
    (k_s : O → itree (crisE.{ug} «Σ») R_s)
    (k_t : O → itree (crisE.{ug} «Σ») R_t) :
    iprop(∀ (ret : O), sim Ep g RR true true (k_s ret) (k_t ret)) ⊢
    sim Ep g RR ps pt
      (msim_io_src (I := I) (O := O) (fn := fn) (varg := arg) k_s)
      (msim_io_tgt (I := I) (O := O) (fn := fn) (varg := arg) k_t) := by
  rw [wsim_eq]
  iintro H Hwinv
  iapply isim_io
  iintro %ret
  ispecialize H $$ %ret
  iapply H $$ Hwinv

@[rocq_alias wsim_tau_src]
theorem wsim_tau_src (i_s : itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    sim Ep g RR true pt i_s i_t ⊢
    sim Ep g RR ps pt (Tau i_s) i_t := by
  rw [wsim_eq]
  iintro H Hwinv
  iapply isim_tau_src
  iapply H $$ Hwinv

@[rocq_alias wsim_tau_tgt]
theorem wsim_tau_tgt (i_s : itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    sim Ep g RR ps true i_s i_t ⊢
    sim Ep g RR ps pt i_s (Tau i_t) := by
  rw [wsim_eq]
  iintro H Hwinv
  iapply isim_tau_tgt
  iapply H $$ Hwinv

@[rocq_alias wsim_inline_src]
theorem wsim_inline_src (fn : String) (arg : Any.t.{ug})
    (f_s : fbody.{ug} «Σ»)
    (k_s : Any.t.{ug} → itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t)
    (FIND : PartialMap.get? fl_s (fname.funid fn) = some (some f_s)) :
    sim Ep g RR true pt (ret <- f_s arg ;; Tau (k_s ret)) i_t ⊢
    sim Ep g RR ps pt (msim_call_src (fn := fn) (varg := arg) k_s) i_t := by
  rw [wsim_eq]
  iintro H Hwinv
  iapply isim_inline_src
  · exact FIND
  · iapply H $$ Hwinv

@[rocq_alias wsim_inline_tgt]
theorem wsim_inline_tgt (fn : String) (arg : Any.t.{ug})
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (f_t : fbody.{ug} «Σ»)
    (k_t : Any.t.{ug} → itree (crisE.{ug} «Σ») R_t)
    (FIND : PartialMap.get? fl_t (fname.funid fn) = some (some f_t)) :
    sim Ep g RR ps true i_s (ret <- f_t arg ;; Tau (k_t ret)) ⊢
    sim Ep g RR ps pt i_s (msim_call_tgt (fn := fn) (varg := arg) k_t) := by
  rw [wsim_eq]
  iintro H Hwinv
  iapply isim_inline_tgt
  · exact FIND
  · iapply H $$ Hwinv

@[rocq_alias wsim_take_src]
theorem wsim_take_src (X : Type (ug+1))
    (k_s : X → itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    iprop(∀ x, sim Ep g RR true pt (k_s x) i_t) ⊢
    sim Ep g RR ps pt (msim_take_src (X := X) k_s) i_t := by
  rw [wsim_eq]
  iintro H Hwinv
  iapply isim_take_src
  iintro %x
  ispecialize H $$ %x
  iapply H $$ Hwinv

@[rocq_alias wsim_take_src_fspec]
theorem wsim_take_src_fspec (fsp : fspec.{ug} «Σ»)
    (k_s : FSpec.{ug} «Σ» (fspec_to_rel fsp) → itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    iprop(∀ x, sim Ep g RR true pt
      (k_s (FSpec_mk (fsp.precond x) (fsp.postcond x)
        (fspec_to_rel_satisfy fsp x))) i_t) ⊢
    sim Ep g RR ps pt
      (msim_take_src (X := FSpec.{ug} «Σ» (fspec_to_rel fsp)) k_s) i_t := by
  rw [wsim_eq]
  iintro H Hwinv
  iapply isim_take_src_fspec
  iintro %x
  ispecialize H $$ %x
  iapply H $$ Hwinv

@[rocq_alias wsim_take_tgt]
theorem wsim_take_tgt (X : Type (ug+1))
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (k_t : X → itree (crisE.{ug} «Σ») R_t) :
    iprop(∃ x, sim Ep g RR ps true i_s (k_t x)) ⊢
    sim Ep g RR ps pt i_s (msim_take_tgt (X := X) k_t) := by
  rw [wsim_eq]
  iintro ⟨%x, H⟩ Hwinv
  iapply isim_take_tgt
  iexists x
  iapply H $$ Hwinv

@[rocq_alias wsim_take_tgt_fspec]
theorem wsim_take_tgt_fspec (fsp : fspec.{ug} «Σ»)
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (k_t : FSpec.{ug} «Σ» (fspec_to_rel fsp) → itree (crisE.{ug} «Σ») R_t) :
    iprop(∃ x, sim Ep g RR ps true i_s
      (k_t (FSpec_mk (fsp.precond x) (fsp.postcond x)
        (fspec_to_rel_satisfy fsp x)))) ⊢
    sim Ep g RR ps pt i_s
      (msim_take_tgt (X := FSpec.{ug} «Σ» (fspec_to_rel fsp)) k_t) := by
  rw [wsim_eq]
  iintro ⟨%x, H⟩ Hwinv
  iapply isim_take_tgt_fspec
  iexists x
  iapply H $$ Hwinv

@[rocq_alias wsim_choose_src]
theorem wsim_choose_src (X : Type (ug+1))
    (k_s : X → itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    iprop(∃ x, sim Ep g RR true pt (k_s x) i_t) ⊢
    sim Ep g RR ps pt (msim_choose_src (X := X) k_s) i_t := by
  rw [wsim_eq]
  iintro ⟨%x, H⟩ Hwinv
  iapply isim_choose_src
  iexists x
  iapply H $$ Hwinv

@[rocq_alias wsim_choose_src_fspec]
theorem wsim_choose_src_fspec (fsp : fspec.{ug} «Σ»)
    (k_s : FSpec.{ug} «Σ» (fspec_to_rel fsp) → itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    iprop(∃ x, sim Ep g RR true pt
      (k_s (FSpec_mk (fsp.precond x) (fsp.postcond x)
        (fspec_to_rel_satisfy fsp x))) i_t) ⊢
    sim Ep g RR ps pt
      (msim_choose_src (X := FSpec.{ug} «Σ» (fspec_to_rel fsp)) k_s) i_t := by
  rw [wsim_eq]
  iintro ⟨%x, H⟩ Hwinv
  iapply isim_choose_src_fspec
  iexists x
  iapply H $$ Hwinv

@[rocq_alias wsim_choose_tgt]
theorem wsim_choose_tgt (X : Type (ug+1))
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (k_t : X → itree (crisE.{ug} «Σ») R_t) :
    iprop(∀ x, sim Ep g RR ps true i_s (k_t x)) ⊢
    sim Ep g RR ps pt i_s (msim_choose_tgt (X := X) k_t) := by
  rw [wsim_eq]
  iintro H Hwinv
  iapply isim_choose_tgt
  iintro %x
  ispecialize H $$ %x
  iapply H $$ Hwinv

@[rocq_alias wsim_choose_tgt_fspec]
theorem wsim_choose_tgt_fspec (fsp : fspec.{ug} «Σ»)
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (k_t : FSpec.{ug} «Σ» (fspec_to_rel fsp) → itree (crisE.{ug} «Σ») R_t) :
    iprop(∀ x, sim Ep g RR ps true i_s
      (k_t (FSpec_mk (fsp.precond x) (fsp.postcond x)
        (fspec_to_rel_satisfy fsp x)))) ⊢
    sim Ep g RR ps pt i_s
      (msim_choose_tgt (X := FSpec.{ug} «Σ» (fspec_to_rel fsp)) k_t) := by
  rw [wsim_eq]
  iintro H Hwinv
  iapply isim_choose_tgt_fspec
  iintro %x
  ispecialize H $$ %x
  iapply H $$ Hwinv

@[rocq_alias wsim_sput_src]
theorem wsim_sput_src (k : key) (v v' : Any.t.{ug})
    (k_s : EventUnit.{ug} → itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    iprop((k ↦src v) ∗ ((k ↦src v') -∗ sim Ep g RR true pt (k_s PUnit.unit) i_t)) ⊢
    sim Ep g RR ps pt (msim_sput_src k v' k_s) i_t := by
  rw [wsim_eq]
  iintro ⟨PT, SIM⟩ Hwinv
  iapply isim_sput_src
  isplitl [PT]
  · iexact PT
  · iintro PT
    iapply SIM $$ PT Hwinv

@[rocq_alias wsim_sput_tgt]
theorem wsim_sput_tgt (k : key) (v v' : Any.t.{ug})
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (k_t : EventUnit.{ug} → itree (crisE.{ug} «Σ») R_t) :
    iprop((k ↦tgt v) ∗ ((k ↦tgt v') -∗ sim Ep g RR ps true i_s (k_t PUnit.unit))) ⊢
    sim Ep g RR ps pt i_s (msim_sput_tgt k v' k_t) := by
  rw [wsim_eq]
  iintro ⟨PT, SIM⟩ Hwinv
  iapply isim_sput_tgt
  isplitl [PT]
  · iexact PT
  · iintro PT
    iapply SIM $$ PT Hwinv

@[rocq_alias wsim_sput_src_uninit]
theorem wsim_sput_src_uninit (k : key) (v' : Any.t.{ug})
    (k_s : EventUnit.{ug} → itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    iprop(uninit_src k ∗ ((k ↦src v') -∗ sim Ep g RR true pt (k_s PUnit.unit) i_t)) ⊢
    sim Ep g RR ps pt (msim_sput_src k v' k_s) i_t := by
  rw [wsim_eq]
  iintro ⟨PT, SIM⟩ Hwinv
  iapply isim_sput_src_uninit
  isplitl [PT]
  · iexact PT
  · iintro PT
    iapply SIM $$ PT Hwinv

@[rocq_alias wsim_sput_tgt_uninit]
theorem wsim_sput_tgt_uninit (k : key) (v' : Any.t.{ug})
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (k_t : EventUnit.{ug} → itree (crisE.{ug} «Σ») R_t) :
    iprop(uninit_tgt k ∗ ((k ↦tgt v') -∗ sim Ep g RR ps true i_s (k_t PUnit.unit))) ⊢
    sim Ep g RR ps pt i_s (msim_sput_tgt k v' k_t) := by
  rw [wsim_eq]
  iintro ⟨PT, SIM⟩ Hwinv
  iapply isim_sput_tgt_uninit
  isplitl [PT]
  · iexact PT
  · iintro PT
    iapply SIM $$ PT Hwinv

@[rocq_alias wsim_sget_src]
theorem wsim_sget_src (k : key) (v : Any.t.{ug})
    (k_s : Any.t.{ug} → itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    iprop((k ↦src v) ∗ ((k ↦src v) -∗ sim Ep g RR true pt (k_s v) i_t)) ⊢
    sim Ep g RR ps pt (msim_sget_src k k_s) i_t := by
  rw [wsim_eq]
  iintro ⟨PT, SIM⟩ Hwinv
  iapply isim_sget_src
  isplitl [PT]
  · iexact PT
  · iintro PT
    iapply SIM $$ PT Hwinv

@[rocq_alias wsim_sget_tgt]
theorem wsim_sget_tgt (k : key) (v : Any.t.{ug})
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (k_t : Any.t.{ug} → itree (crisE.{ug} «Σ») R_t) :
    iprop((k ↦tgt v) ∗ ((k ↦tgt v) -∗ sim Ep g RR ps true i_s (k_t v))) ⊢
    sim Ep g RR ps pt i_s (msim_sget_tgt k k_t) := by
  rw [wsim_eq]
  iintro ⟨PT, SIM⟩ Hwinv
  iapply isim_sget_tgt
  isplitl [PT]
  · iexact PT
  · iintro PT
    iapply SIM $$ PT Hwinv

@[rocq_alias wsim_sget_src_uninit]
theorem wsim_sget_src_uninit (k : key)
    (k_s : Any.t.{ug} → itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    iprop(uninit_src k ∗ (uninit_src k -∗
      sim Ep g RR true pt
        (k_s (Any.upcast (T := ULift.{ug,0} Unit) (ULift.up ()))) i_t)) ⊢
    sim Ep g RR ps pt (msim_sget_src k k_s) i_t := by
  rw [wsim_eq]
  iintro ⟨PT, SIM⟩ Hwinv
  iapply isim_sget_src_uninit
  isplitl [PT]
  · iexact PT
  · iintro PT
    iapply SIM $$ PT Hwinv

@[rocq_alias wsim_sget_tgt_uninit]
theorem wsim_sget_tgt_uninit (k : key)
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (k_t : Any.t.{ug} → itree (crisE.{ug} «Σ») R_t) :
    iprop(uninit_tgt k ∗ (uninit_tgt k -∗
      sim Ep g RR ps true i_s
        (k_t (Any.upcast (T := ULift.{ug,0} Unit) (ULift.up ()))))) ⊢
    sim Ep g RR ps pt i_s (msim_sget_tgt k k_t) := by
  rw [wsim_eq]
  iintro ⟨PT, SIM⟩ Hwinv
  iapply isim_sget_tgt_uninit
  isplitl [PT]
  · iexact PT
  · iintro PT
    iapply SIM $$ PT Hwinv

@[rocq_alias wsim_assume_src]
theorem wsim_assume_src (P : iProp «Σ»)
    (k_s : EventUnit.{ug} → itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    iprop(P -∗ sim Ep g RR true pt (k_s PUnit.unit) i_t) ⊢
    sim Ep g RR ps pt (msim_assume_src P k_s) i_t := by
  rw [wsim_eq]
  iintro SIM Hwinv
  iapply isim_assume_src
  iintro P
  iapply SIM $$ P Hwinv

@[rocq_alias wsim_assume_res_src]
theorem wsim_assume_res_src (a : GRAUR «Σ»)
    (k_s : EventUnit.{ug} → itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    iprop(Own a -∗ sim Ep g RR true pt (k_s PUnit.unit) i_t) ⊢
    sim Ep g RR ps pt (msim_assume_res_src a k_s) i_t := by
  rw [wsim_eq]
  iintro SIM Hwinv
  iapply isim_assume_res_src
  iintro A
  iapply SIM $$ A Hwinv

@[rocq_alias wsim_assume_tgt]
theorem wsim_assume_tgt (P : iProp «Σ»)
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (k_t : EventUnit.{ug} → itree (crisE.{ug} «Σ») R_t) :
    iprop(P ∗ sim Ep g RR ps true i_s (k_t PUnit.unit)) ⊢
    sim Ep g RR ps pt i_s (msim_assume_tgt P k_t) := by
  rw [wsim_eq]
  iintro ⟨P, SIM⟩ Hwinv
  iapply isim_assume_tgt
  isplitl [P]
  · iexact P
  · iapply SIM $$ Hwinv

@[rocq_alias wsim_assume_res_tgt]
theorem wsim_assume_res_tgt (a : GRAUR «Σ»)
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (k_t : EventUnit.{ug} → itree (crisE.{ug} «Σ») R_t) :
    iprop(Own a ∗ sim Ep g RR ps true i_s (k_t PUnit.unit)) ⊢
    sim Ep g RR ps pt i_s (msim_assume_res_tgt a k_t) := by
  rw [wsim_eq]
  iintro ⟨A, SIM⟩ Hwinv
  iapply isim_assume_res_tgt
  isplitl [A]
  · iexact A
  · iapply SIM $$ Hwinv

@[rocq_alias wsim_guarantee_src]
theorem wsim_guarantee_src (P : iProp «Σ»)
    (k_s : EventUnit.{ug} → itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    iprop(P ∗ sim Ep g RR true pt (k_s PUnit.unit) i_t) ⊢
    sim Ep g RR ps pt (msim_guarantee_src P k_s) i_t := by
  rw [wsim_eq]
  iintro ⟨P, SIM⟩ Hwinv
  iapply isim_guarantee_src
  isplitl [P]
  · iexact P
  · iapply SIM $$ Hwinv

@[rocq_alias wsim_guarantee_tgt]
theorem wsim_guarantee_tgt (P : iProp «Σ»)
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (k_t : EventUnit.{ug} → itree (crisE.{ug} «Σ») R_t) :
    iprop(P -∗ sim Ep g RR ps true i_s (k_t PUnit.unit)) ⊢
    sim Ep g RR ps pt i_s (msim_guarantee_tgt P k_t) := by
  rw [wsim_eq]
  iintro SIM Hwinv
  iapply isim_guarantee_tgt
  iintro P
  iapply SIM $$ P Hwinv

@[rocq_alias wsim_spawn]
theorem wsim_spawn (fn : String) (args : Any.t.{ug})
    (k_s : EventNat.{ug} → itree (crisE.{ug} «Σ») R_s)
    (k_t : EventNat.{ug} → itree (crisE.{ug} «Σ») R_t) :
    iprop(∀ tid, sim Ep g RR true true (k_s tid) (k_t tid)) ⊢
    sim Ep g RR ps pt
      (msim_spawn_src (fn := fn) (varg := args) k_s)
      (msim_spawn_tgt (fn := fn) (varg := args) k_t) := by
  rw [wsim_eq]
  iintro SIM Hwinv
  iapply isim_spawn
  iintro %tid
  ispecialize SIM $$ %tid
  iapply SIM $$ Hwinv

@[rocq_alias wsim_yield]
theorem wsim_yield (tid : Nat)
    (k_s : EventUnit.{ug} → itree (crisE.{ug} «Σ») R_s)
    (k_t : EventUnit.{ug} → itree (crisE.{ug} «Σ») R_t) :
    iprop(Ist ∗ (Ist -∗ sim Ep g RR true true (k_s PUnit.unit) (k_t PUnit.unit))) ⊢
    sim Ep g RR ps pt
      (msim_yield_src (tid := tid) k_s)
      (msim_yield_tgt (tid := tid) k_t) := by
  rw [wsim_eq]
  iintro ⟨HIST, SIM⟩ Hwinv
  iapply isim_yield
  isplitl [HIST]
  · iexact HIST
  · iintro HIST
    iapply SIM $$ HIST Hwinv

@[rocq_alias wsim_gettid]
theorem wsim_gettid
    (k_s : EventNat.{ug} → itree (crisE.{ug} «Σ») R_s)
    (k_t : EventNat.{ug} → itree (crisE.{ug} «Σ») R_t) :
    iprop(∀ tid, sim Ep g RR true true (k_s tid) (k_t tid)) ⊢
    sim Ep g RR ps pt (msim_gettid_src k_s) (msim_gettid_tgt k_t) := by
  rw [wsim_eq]
  iintro SIM Hwinv
  iapply isim_gettid
  iintro %tid
  ispecialize SIM $$ %tid
  iapply SIM $$ Hwinv

@[rocq_alias wsim_reset]
theorem wsim_reset (i_s : itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    sim Ep g RR false false i_s i_t ⊢ sim Ep g RR ps pt i_s i_t := by
  rw [wsim_eq]
  iintro SIM Hwinv
  iapply isim_reset
  iapply SIM $$ Hwinv

@[rocq_alias wsim_progress]
theorem wsim_progress (i_s : itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) Ep -∗
      g R_s R_t RR false false i_s i_t) ⊢
    sim Ep g RR true true i_s i_t := by
  rw [wsim_eq]
  iintro SIM Hwinv
  iapply isim_progress
  iapply SIM $$ Hwinv

@[rocq_alias wsim_flag_mon]
theorem wsim_flag_mon (i_s : itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) (ps0 pt0 : Bool)
    (PSLE : ps0 = true → ps = true) (PTLE : pt0 = true → pt = true) :
    sim Ep g RR ps0 pt0 i_s i_t ⊢ sim Ep g RR ps pt i_s i_t := by
  rw [wsim_eq]
  iintro SIM Hwinv
  iapply isim_flag_mon
  · exact PSLE
  · exact PTLE
  · iapply SIM $$ Hwinv

@[rocq_alias wsim_coind]
theorem wsim_coind
    (A : Type u) (P : A → iProp «Σ»)
    (RsA : A → Type rs) (RtA : A → Type rt)
    (RRA : ∀ a, retr_type.{ug,rs,rt} «Σ» (RsA a) (RtA a))
    (psA ptA : A → Bool)
    (srcA : ∀ a, itree (crisE.{ug} «Σ») (RsA a))
    (tgtA : ∀ a, itree (crisE.{ug} «Σ») (RtA a))
    (COIND : ∀ (g0 : isim_rel.{ug,rs,rt} «Σ»),
      (∀ Rs Rt RR ps pt src tgt,
        g Rs Rt RR ps pt src tgt ⊢ g0 Rs Rt RR ps pt src tgt) →
      (∀ a, iprop(P a ∗ winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) Ep) ⊢
        g0 (RsA a) (RtA a) (RRA a) (psA a) (ptA a) (srcA a) (tgtA a)) →
      ∀ a, P a ⊢
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g0
          (RsA a) (RtA a) (RRA a) (psA a) (ptA a) (srcA a) (tgtA a)) :
    ∀ a, P a ⊢
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g
        (RsA a) (RtA a) (RRA a) (psA a) (ptA a) (srcA a) (tgtA a) := by
  rw [wsim_eq]
  intro a
  iintro HP Hwinv
  iapply (isim_coind (ctx := contextuality.open) (fl_src := fl_s)
    (fl_tgt := fl_t) (Ist := Ist) g A
    (fun a => iprop(P a ∗ winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) Ep))
    RsA RtA RRA psA ptA srcA tgtA)
  · intro g0 INC CIH a0
    iintro ⟨HP, Hwinv⟩
    have SIM := COIND g0 INC CIH a0
    rw [wsim_eq] at SIM
    iapply SIM $$ HP Hwinv
  · isplitl [HP]
    · iexact HP
    · iexact Hwinv

@[rocq_alias wsim_frame]
theorem wsim_frame (P : iProp «Σ»)
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    iprop(P ∗ sim Ep g RR ps pt i_s i_t) ⊢
    sim Ep g (fun r_s r_t => iprop(P ∗ RR r_s r_t)) ps pt i_s i_t := by
  rw [wsim_eq]
  iintro ⟨P, SIM⟩ Hwinv
  iapply isim_frame
  isplitl [P]
  · iexact P
  · iapply SIM $$ Hwinv

@[rocq_alias wsim_bind]
theorem wsim_bind {Qs : Type rs} {Qt : Type rt}
    (QQ : retr_type.{ug,rs,rt} «Σ» Qs Qt)
    (i_s : itree (crisE.{ug} «Σ») Qs)
    (i_t : itree (crisE.{ug} «Σ») Qt)
    (k_s : Qs → itree (crisE.{ug} «Σ») R_s)
    (k_t : Qt → itree (crisE.{ug} «Σ») R_t) :
    iprop(wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g
        Qs Qt QQ ps pt i_s i_t ∗
      (∀ r_s r_t, QQ r_s r_t -∗
        sim ((∅, ∅) : CoPset × CoPset) g RR false false (k_s r_s) (k_t r_t))) ⊢
    sim Ep g RR ps pt (r_s <- i_s ;; k_s r_s) (r_t <- i_t ;; k_t r_t) := by
  rw [wsim_eq]
  iintro ⟨SIM, CONT⟩ Hwinv
  ihave ⟨Hwinv, Hempty⟩ := winv_split_empty (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) Ep $$ Hwinv
  iapply isim_bind
  isplitl [SIM Hwinv]
  · iapply SIM $$ Hwinv
  · iintro %r_s %r_t QQ
    ispecialize CONT $$ %r_s %r_t
    iapply CONT $$ QQ Hempty

/- Heterogeneous intermediate return universes require the bottom-relation
bridge corresponding to Rocq's universe-polymorphic `wsim_bind`. -/
theorem wsim_bind_ibot.{qs,qt}
    {Qs : Type qs} {Qt : Type qt}
    (QQ : retr_type.{ug,qs,qt} «Σ» Qs Qt)
    (i_s : itree (crisE.{ug} «Σ») Qs)
    (i_t : itree (crisE.{ug} «Σ») Qt)
    (k_s : Qs → itree (crisE.{ug} «Σ») R_s)
    (k_t : Qt → itree (crisE.{ug} «Σ») R_t) :
    iprop(wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep
        (ibot («Σ» := «Σ»)) Qs Qt QQ ps pt i_s i_t ∗
      (∀ r_s r_t, QQ r_s r_t -∗
        sim ((∅, ∅) : CoPset × CoPset) (ibot («Σ» := «Σ»)) RR
          false false (k_s r_s) (k_t r_t))) ⊢
    sim Ep (ibot («Σ» := «Σ»)) RR ps pt
      (r_s <- i_s ;; k_s r_s) (r_t <- i_t ;; k_t r_t) := by
  iintro ⟨SIM, CONT⟩
  simp only [wsim_eq]
  iintro Hwinv
  ihave ⟨Hwinv, Hempty⟩ := winv_split_empty (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) Ep $$ Hwinv
  iapply (isim_bind_ibot (ctx := contextuality.open) (fl_src := fl_s)
    (fl_tgt := fl_t) (Ist := Ist) (RR := RR) (QQ := QQ)
    (ps := ps) (pt := pt) (i_src := i_s) (i_tgt := i_t)
    (k_src := k_s) (k_tgt := k_t))
  isplitl [SIM Hwinv]
  · iapply SIM $$ Hwinv
  · iintro %r_s %r_t HQQ
    ispecialize CONT $$ %r_s %r_t
    iapply CONT $$ HQQ Hempty

/-! Lemmas that use `«WP»` typeclasses. -/

@[rocq_alias wsim_guarantee_src_WP]
theorem wsim_guarantee_src_WP {P : iProp «Σ»}
    [i : «WP» (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) P]
    (k_s : EventUnit.{ug} → itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t)
    (Ew E : CoPset)
    (HsubEw : WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P) ⊆ Ew)
    (HsubE : WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P) ⊆ E) :
    iprop(WP_remainder (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P) ∗
      sim (Ew \ WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P),
           E \ WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P))
        g RR true pt (k_s PUnit.unit) i_t) ⊢
    sim (Ew, E) g RR ps pt (msim_guarantee_src P k_s) i_t := by
  rw [wsim_eq]
  iintro ⟨P, SIM⟩ I
  let EP : CoPset := WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P)
  have hEwDisj : EP ## (Ew \ EP) := Iris.Std.LawfulSet.disjoint_diff_right
  have hEDisj : EP ## (E \ EP) := Iris.Std.LawfulSet.disjoint_diff_right
  have hEwUnion : EP ∪ (Ew \ EP) = Ew := Iris.Std.LawfulSet.subset_union_diff HsubEw
  have hEUnion : EP ∪ (E \ EP) = E := Iris.Std.LawfulSet.subset_union_diff HsubE
  have hSplit := winv_split (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    EP (Ew \ EP) EP (E \ EP) hEwDisj hEDisj
  have hRw : ((EP ∪ (Ew \ EP), EP ∪ (E \ EP)) : CoPset × CoPset) = (Ew, E) := by
    rw [hEwUnion, hEUnion]
  rw [hRw] at hSplit
  ihave ⟨I1, I2⟩ := hSplit $$ I
  iapply isim_guarantee_src
  isplitl [I1 P]
  · iapply (WP_iff (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P))
    isplitl [I1]
    · iexact I1
    · iexact P
  · iapply SIM $$ I2

@[rocq_alias wsim_assume_src_WP]
theorem wsim_assume_src_WP {P : iProp «Σ»}
    [i : «WP» (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) P]
    (k_s : EventUnit.{ug} → itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    iprop(WP_remainder (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P) -∗
      sim (Ep.1 ∪ WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P),
           Ep.2 ∪ WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P))
        g RR true pt (k_s PUnit.unit) i_t) ⊢
    sim Ep g RR ps pt (msim_assume_src P k_s) i_t := by
  obtain ⟨Ew, E⟩ := Ep
  rw [wsim_eq]
  iintro SIM I1
  iapply isim_assume_src
  iintro P
  let EP : CoPset := WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P)
  ihave ⟨I, Q⟩ := (WP_iff (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P)) $$ P
  ihave IQ : iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (Ew, E) ∗
      winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (EP, EP)) $$ [I1 I]
  · isplitl [I1]
    · iexact I1
    · iexact I
  imod (winv_merge (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    Ew EP E EP) $$ IQ with ⟨I, _⟩
  iapply SIM $$ Q I

@[rocq_alias wsim_assume_tgt_WP]
theorem wsim_assume_tgt_WP {P : iProp «Σ»}
    [i : «WP» (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) P]
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (k_t : EventUnit.{ug} → itree (crisE.{ug} «Σ») R_t)
    (Ew E : CoPset)
    (HsubEw : WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P) ⊆ Ew)
    (HsubE : WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P) ⊆ E) :
    iprop(WP_remainder (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P) ∗
      sim (Ew \ WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P),
           E \ WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P))
        g RR ps true i_s (k_t PUnit.unit)) ⊢
    sim (Ew, E) g RR ps pt i_s (msim_assume_tgt P k_t) := by
  rw [wsim_eq]
  iintro ⟨P, SIM⟩ I
  let EP : CoPset := WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P)
  have hEwDisj : EP ## (Ew \ EP) := Iris.Std.LawfulSet.disjoint_diff_right
  have hEDisj : EP ## (E \ EP) := Iris.Std.LawfulSet.disjoint_diff_right
  have hEwUnion : EP ∪ (Ew \ EP) = Ew := Iris.Std.LawfulSet.subset_union_diff HsubEw
  have hEUnion : EP ∪ (E \ EP) = E := Iris.Std.LawfulSet.subset_union_diff HsubE
  have hSplit := winv_split (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    EP (Ew \ EP) EP (E \ EP) hEwDisj hEDisj
  have hRw : ((EP ∪ (Ew \ EP), EP ∪ (E \ EP)) : CoPset × CoPset) = (Ew, E) := by
    rw [hEwUnion, hEUnion]
  rw [hRw] at hSplit
  ihave ⟨I1, I2⟩ := hSplit $$ I
  iapply isim_assume_tgt
  isplitl [I1 P]
  · iapply (WP_iff (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P))
    isplitl [I1]
    · iexact I1
    · iexact P
  · iapply SIM $$ I2

@[rocq_alias wsim_guarantee_tgt_WP]
theorem wsim_guarantee_tgt_WP {P : iProp «Σ»}
    [i : «WP» (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) P]
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (k_t : EventUnit.{ug} → itree (crisE.{ug} «Σ») R_t) :
    iprop(WP_remainder (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P) -∗
      sim (Ep.1 ∪ WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P),
           Ep.2 ∪ WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P))
        g RR ps true i_s (k_t PUnit.unit)) ⊢
    sim Ep g RR ps pt i_s (msim_guarantee_tgt P k_t) := by
  obtain ⟨Ew, E⟩ := Ep
  iintro SIM0
  iapply (wsim_guarantee_tgt (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist)
    (R_s := R_s) (R_t := R_t) (Ep := (Ew, E)) (g := g) (RR := RR)
    (ps := ps) (pt := pt) P i_s k_t)
  iintro P
  ihave ⟨P1, P2⟩ := (WP_iff (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P)) $$ P
  rw [wsim_eq]
  iintro I
  ihave PI : iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (Ew, E) ∗
      winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P),
         WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P))) $$ [I P1]
  · isplitl [I]
    · iexact I
    · iexact P1
  imod (winv_merge (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    Ew (WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P))
    E (WP_space (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (P := P))) $$ PI with ⟨I, _⟩
  iapply SIM0 $$ P2 I

/-! Derived lemmas. -/

@[rocq_alias wsim_unwrapU_src]
theorem wsim_unwrapU_src (X : Type u) (x : Option X)
    (k_s : X → itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    iprop(∀ x', ⌜x = some x'⌝ -∗ sim Ep g RR ps pt (k_s x') i_t) ⊢
    sim Ep g RR ps pt
      (x' <- unwrapU (E := crisE.{ug} «Σ») x ;; k_s x') i_t := by
  rw [wsim_eq]
  iintro H I
  iapply isim_unwrapU_src
  iintro %x'
  iintro Hsome
  ispecialize H $$ %x'
  iapply H $$ Hsome I

@[rocq_alias wsim_unwrapN_src]
theorem wsim_unwrapN_src (X : Type u) (x : Option X)
    (k_s : X → itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    iprop(∃ x', ⌜x = some x'⌝ ∗ sim Ep g RR ps pt (k_s x') i_t) ⊢
    sim Ep g RR ps pt
      (x' <- unwrapN (E := crisE.{ug} «Σ») x ;; k_s x') i_t := by
  rw [wsim_eq]
  iintro ⟨%x', Hsome, H⟩ I
  iapply isim_unwrapN_src
  iexists x'
  isplitl [Hsome]
  · iexact Hsome
  · iapply H $$ I

@[rocq_alias wsim_asm_src]
theorem wsim_asm_src (P : Prop)
    (k_s : Unit → itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    iprop(⌜P⌝ -∗ sim Ep g RR true pt (k_s ()) i_t) ⊢
    sim Ep g RR ps pt
      (u <- assume (E := crisE.{ug} «Σ») P ;; k_s u) i_t := by
  rw [wsim_eq]
  iintro H I
  iapply isim_asm_src
  iintro %HP
  iapply H
  · ipure_intro
    exact HP
  · iexact I

@[rocq_alias wsim_asm_tgt]
theorem wsim_asm_tgt (P : Prop)
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (k_t : Unit → itree (crisE.{ug} «Σ») R_t) :
    iprop(⌜P⌝ ∗ sim Ep g RR ps true i_s (k_t ())) ⊢
    sim Ep g RR ps pt i_s
      (u <- assume (E := crisE.{ug} «Σ») P ;; k_t u) := by
  rw [wsim_eq]
  iintro ⟨%HP, H⟩ I
  iapply isim_asm_tgt
  · exact HP
  · iapply H $$ I

@[rocq_alias wsim_guar_src]
theorem wsim_guar_src (P : Prop)
    (k_s : Unit → itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    iprop(⌜P⌝ ∗ sim Ep g RR true pt (k_s ()) i_t) ⊢
    sim Ep g RR ps pt
      (u <- guarantee (E := crisE.{ug} «Σ») P ;; k_s u) i_t := by
  rw [wsim_eq]
  iintro ⟨%HP, H⟩ I
  iapply isim_guar_src
  isplitl []
  · ipure_intro
    exact HP
  · iapply H $$ I

@[rocq_alias wsim_guar_tgt]
theorem wsim_guar_tgt (P : Prop)
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (k_t : Unit → itree (crisE.{ug} «Σ») R_t) :
    iprop(⌜P⌝ -∗ sim Ep g RR ps true i_s (k_t ())) ⊢
    sim Ep g RR ps pt i_s
      (u <- guarantee (E := crisE.{ug} «Σ») P ;; k_t u) := by
  rw [wsim_eq]
  iintro H I
  iapply isim_guar_tgt
  iintro %HP
  iapply H
  · ipure_intro
    exact HP
  · iexact I

@[rocq_alias wsim_mono_knowledge]
theorem wsim_mono_knowledge
    (g0 : isim_rel.{ug,rs,rt} «Σ»)
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t)
    (MON1 : ∀ Rs Rt RR ps pt i_src i_tgt,
      g0 Rs Rt RR ps pt i_src i_tgt ⊢
        iprop(|==> g Rs Rt RR ps pt i_src i_tgt)) :
    sim Ep g0 RR ps pt i_s i_t ⊢ sim Ep g RR ps pt i_s i_t := by
  rw [wsim_eq]
  iintro SIM I
  iapply isim_mono_knowledge
  · exact MON1
  · iapply SIM $$ I

@[rocq_alias wsim_mono]
theorem wsim_mono
    (RR0 : retr_type.{ug,rs,rt} «Σ» R_s R_t)
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t)
    (MONO : ∀ ret_src ret_tgt, RR0 ret_src ret_tgt ⊢ RR ret_src ret_tgt) :
    sim Ep g RR0 ps pt i_s i_t ⊢ sim Ep g RR ps pt i_s i_t := by
  rw [wsim_eq]
  iintro SIM I
  iapply isim_mono
  · exact MONO
  · iapply SIM $$ I

@[rocq_alias wsim_init_winv]
theorem wsim_init_winv
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t)
    (Ew E Ew' E' : CoPset) :
    iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (Ew', E') ∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
        (Ew ∪ Ew', E ∪ E') g R_s R_t RR ps pt i_s i_t) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist
      (Ew, E) g R_s R_t RR ps pt i_s i_t := by
  rw [wsim_eq]
  iintro ⟨P, SIM⟩ I
  iapply isim_upd
  ihave PI : iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (Ew, E) ∗
      winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (Ew', E')) $$ [I P]
  · isplitl [I]
    · iexact I
    · iexact P
  imod (winv_merge (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    Ew Ew' E E') $$ PI with ⟨I, _⟩
  iapply SIM $$ I

@[rocq_alias wsim_fupd]
theorem wsim_fupd (m : Nat) (Ew E1 E2 : CoPset)
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    (=|m,Ew|={E2,E1}=>
      (wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (Ew, E1)
        g R_s R_t RR ps pt i_s i_t)) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (Ew, E2)
      g R_s R_t RR ps pt i_s i_t := by
  rw [wsim_eq]
  iintro SIM I
  iunfold winv in I
  icases I with ⟨O, E, %n, W⟩
  iunfold wsats in W
  icases W with ⟨WA, W⟩
  let nm := max n m
  have hm : m ≤ nm := Nat.le_max_right n m
  have hn : n ≤ nm := Nat.le_max_left n m
  ihave SIMnm := (fupd_mon (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    m nm Ew E2 E1
    (wsim_def (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      fl_s fl_t Ist (Ew, E1) g R_s R_t RR ps pt i_s i_t) hm) $$ SIM
  imod (wsatl_mon (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
    n nm Ew hn) $$ [WA W] with ⟨WA, W⟩
  · isplitl [WA]
    · iexact WA
    · iexact W
  ieval (rewrite [uPred_fupd_eq]) in SIMnm
  iunfold uPred_fupd_def, own_bupd in SIMnm
  imod SIMnm $$ [W E] O with ⟨O, W, E, SIM⟩
  · isplitl [W]
    · iexact W
    · iexact E
  iapply SIM
  iunfold winv
  isplitl [O]
  · iexact O
  · isplitl [E]
    · iexact E
    · iexists nm
      iunfold wsats
      isplitl [WA]
      · iexact WA
      · iexact W

@[rocq_alias wsim_own_upd]
theorem wsim_own_upd
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    own_bupd («Σ» := «Σ») (sim Ep g RR ps pt i_s i_t) ⊢
    sim Ep g RR ps pt i_s i_t := by
  obtain ⟨Ew, E2⟩ := Ep
  iintro SIM
  iapply (wsim_fupd (Γ := Γ) (α := α) (β := β)
    (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t)
    (g := g) (RR := RR) (ps := ps) (pt := pt) 0 Ew E2 E2 i_s i_t)
  rw [uPred_fupd_eq]
  iunfold uPred_fupd_def, own_bupd
  iintro ⟨W, E⟩ O
  iunfold own_bupd in SIM
  imod SIM $$ O with ⟨O, SIM⟩
  imodintro
  isplitl [O]
  · iexact O
  · isplitl [W]
    · iexact W
    · isplitl [E]
      · iexact E
      · iexact SIM

@[rocq_alias wsim_upd]
theorem wsim_upd
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    iprop(|==> sim Ep g RR ps pt i_s i_t) ⊢
    sim Ep g RR ps pt i_s i_t := by
  rw [wsim_eq]
  iintro SIM I
  iapply isim_upd
  imod SIM with SIM
  imodintro
  iapply SIM $$ I

/-! Proof-mode instances. -/

@[rocq_alias wsim_elim_own_upd]
instance wsim_elim_own_upd (P : iProp «Σ») (p : Bool)
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    Iris.ProofMode.ElimModal True p io false (own_bupd («Σ» := «Σ») P) P
      (sim Ep g RR ps pt i_s i_t) (sim Ep g RR ps pt i_s i_t) where
  elim_modal _ :=
    (BI.sep_mono_left (P := iprop(□?p (own_bupd («Σ» := «Σ») P)))
      (P' := own_bupd («Σ» := «Σ») P)
      (Q := iprop((P : iProp «Σ») -∗ sim Ep g RR ps pt i_s i_t))
      BI.intuitionisticallyIf_elim).trans <|
    (own_bupd_frame_r («Σ» := «Σ») (P := P)
      (R := iprop((P : iProp «Σ») -∗ sim Ep g RR ps pt i_s i_t))).trans <|
    (own_bupd_mono («Σ» := «Σ»)
      (P := iprop(P ∗ ((P : iProp «Σ») -∗ sim Ep g RR ps pt i_s i_t)))
      (Q := sim Ep g RR ps pt i_s i_t) BI.wand_elim_right).trans
    (wsim_own_upd (Γ := Γ) (α := α) (β := β)
      (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t)
      (Ep := Ep) (g := g) (RR := RR) (ps := ps) (pt := pt) i_s i_t)

@[rocq_alias wsim_elim_upd]
instance wsim_elim_upd (P : iProp «Σ») (p : Bool)
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    Iris.ProofMode.ElimModal True p io false (iprop(|==> P) : iProp «Σ») P
      (sim Ep g RR ps pt i_s i_t) (sim Ep g RR ps pt i_s i_t) where
  elim_modal _ :=
    (BI.sep_mono_left (P := iprop(□?p (|==> P))) (P' := iprop(|==> P))
      (Q := iprop((P : iProp «Σ») -∗ sim Ep g RR ps pt i_s i_t))
      BI.intuitionisticallyIf_elim).trans <|
    Iris.bupd_frame_right.trans <|
    (BIUpdate.mono BI.wand_elim_right).trans
    (wsim_upd (Γ := Γ) (α := α) (β := β)
      (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t)
      (Ep := Ep) (g := g) (RR := RR) (ps := ps) (pt := pt) i_s i_t)

@[rocq_alias wsim_elim_fupd_gen]
instance (priority := 10) wsim_elim_fupd_gen
    (Ew Ew' E0 E1 E2 : CoPset) (n : Nat) (P : iProp «Σ») (p : Bool)
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    Iris.ProofMode.ElimModal (E0 ⊆ E2 ∧ Ew' ⊆ Ew) p io false
      (iprop(=|n,Ew'|={E0,E1}=> P) : iProp «Σ») P
      (sim (Ew, E2) g RR ps pt i_s i_t)
      (sim (Ew, E1 ∪ (E2 \ E0)) g RR ps pt i_s i_t) where
  elim_modal h := by
    refine BIBase.Entails.trans
      (BI.sep_mono_left
        (P := iprop(□?p (=|n,Ew'|={E0,E1}=> P)))
        (P' := iprop(=|n,Ew'|={E0,E1}=> P))
        (Q := iprop((P : iProp «Σ») -∗
          sim (Ew, E1 ∪ (E2 \ E0)) g RR ps pt i_s i_t))
        BI.intuitionisticallyIf_elim) ?_
    iintro ⟨P, SIM⟩
    iapply (wsim_fupd (Γ := Γ) (α := α) (β := β)
      (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t)
      (g := g) (RR := RR) (ps := ps) (pt := pt)
      n Ew (E1 ∪ (E2 \ E0)) E2 i_s i_t)
    iapply (uPred_fupd_mask_frame (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n Ew E2 (E1 ∪ (E2 \ E0)) E0 E1
      (sim (Ew, E1 ∪ (E2 \ E0)) g RR ps pt i_s i_t) h.1)
    iapply (uPred_fupd_mono (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n Ew E0 E1
      iprop(P ∗ ((P : iProp «Σ») -∗
        sim (Ew, E1 ∪ (E2 \ E0)) g RR ps pt i_s i_t))
      (iprop(=|n,Ew|={E1 ∪ (E2 \ E0)}=>
        sim (Ew, E1 ∪ (E2 \ E0)) g RR ps pt i_s i_t) : iProp «Σ») ?_)
    · iintro ⟨P, SIM⟩
      iapply (uPred_fupd_intro (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        n Ew (E1 ∪ (E2 \ E0))
        (sim (Ew, E1 ∪ (E2 \ E0)) g RR ps pt i_s i_t))
      iapply SIM $$ P
    iapply (uPred_fupd_frame_r (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n Ew E0 E1 P
      iprop((P : iProp «Σ») -∗
        sim (Ew, E1 ∪ (E2 \ E0)) g RR ps pt i_s i_t))
    isplitl [P]
    · iapply (fupd_mon_namespace (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        n Ew Ew' E0 E1 P h.2)
      iexact P
    · iexact SIM

@[rocq_alias elim_fupd_wsim_same_mask]
instance elim_fupd_wsim_same_mask
    (Ew Ew' E1 E2 : CoPset) (n : Nat) (p : Bool) (P : iProp «Σ»)
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    Iris.ProofMode.ElimModal (E1 ⊆ E2 ∧ Ew' ⊆ Ew) p io false
      (iprop(=|n,Ew'|={E1}=> P) : iProp «Σ») P
      (sim (Ew, E2) g RR ps pt i_s i_t)
      (sim (Ew, E2) g RR ps pt i_s i_t) where
  elim_modal h := by
    refine BIBase.Entails.trans
      (BI.sep_mono_left
        (P := iprop(□?p (=|n,Ew'|={E1}=> P)))
        (P' := iprop(=|n,Ew'|={E1}=> P))
        (Q := iprop((P : iProp «Σ») -∗ sim (Ew, E2) g RR ps pt i_s i_t))
        BI.intuitionisticallyIf_elim) ?_
    iintro ⟨P, SIM⟩
    iapply (wsim_fupd (Γ := Γ) (α := α) (β := β)
      (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t)
      (g := g) (RR := RR) (ps := ps) (pt := pt) n Ew E2 E2 i_s i_t)
    have hDisj : E1 ## (E2 \ E1) := Iris.Std.LawfulSet.disjoint_diff_right
    have hUnion : E1 ∪ (E2 \ E1) = E2 := Iris.Std.LawfulSet.subset_union_diff h.1
    have hMask := uPred_fupd_mask_frame_r (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n Ew E1 E1 (E2 \ E1) (sim (Ew, E2) g RR ps pt i_s i_t) hDisj
    rw [hUnion] at hMask
    iapply hMask
    iapply (uPred_fupd_mono (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n Ew E1 E1
      iprop(P ∗ ((P : iProp «Σ») -∗ sim (Ew, E2) g RR ps pt i_s i_t))
      (sim (Ew, E2) g RR ps pt i_s i_t) BI.wand_elim_right)
    iapply (uPred_fupd_frame_r (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n Ew E1 E1 P
      iprop((P : iProp «Σ») -∗ sim (Ew, E2) g RR ps pt i_s i_t))
    isplitl [P]
    · iapply (fupd_mon_namespace (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        n Ew Ew' E1 E1 P h.2)
      iexact P
    · iexact SIM

@[rocq_alias elim_fupd_wsim_simple]
instance elim_fupd_wsim_simple
    (Ew Ew' E0 E1 : CoPset) (n : Nat) (P : iProp «Σ») (p : Bool)
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    Iris.ProofMode.ElimModal (Ew' ⊆ Ew) p io false
      (iprop(=|n,Ew'|={E0,E1}=> P) : iProp «Σ») P
      (sim (Ew, E0) g RR ps pt i_s i_t)
      (sim (Ew, E1) g RR ps pt i_s i_t) where
  elim_modal h := by
    refine BIBase.Entails.trans
      (BI.sep_mono_left
        (P := iprop(□?p (=|n,Ew'|={E0,E1}=> P)))
        (P' := iprop(=|n,Ew'|={E0,E1}=> P))
        (Q := iprop((P : iProp «Σ») -∗ sim (Ew, E1) g RR ps pt i_s i_t))
        BI.intuitionisticallyIf_elim) ?_
    iintro ⟨P, SIM⟩
    iapply (wsim_fupd (Γ := Γ) (α := α) (β := β)
      (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t)
      (g := g) (RR := RR) (ps := ps) (pt := pt) n Ew E1 E0 i_s i_t)
    iapply (uPred_fupd_mono (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n Ew E0 E1
      iprop(P ∗ ((P : iProp «Σ») -∗ sim (Ew, E1) g RR ps pt i_s i_t))
      (sim (Ew, E1) g RR ps pt i_s i_t) BI.wand_elim_right)
    iapply (uPred_fupd_frame_r (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n Ew E0 E1 P
      iprop((P : iProp «Σ») -∗ sim (Ew, E1) g RR ps pt i_s i_t))
    isplitl [P]
    · iapply (fupd_mon_namespace (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        n Ew Ew' E0 E1 P h)
      iexact P
    · iexact SIM

set_option synthInstance.checkSynthOrder false in
@[rocq_alias wpsim_add_modal_FUpd]
instance wpsim_add_modal_FUpd
    (Ew E : CoPset) (n : Nat) (P : iProp «Σ»)
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    Iris.ProofMode.AddModal (iprop(=|n,Ew|={E}=> P) : iProp «Σ») P
      (sim (Ew, E) g RR ps pt i_s i_t) where
  add_modal := by
    iintro ⟨P, SIM⟩
    iapply (wsim_fupd (Γ := Γ) (α := α) (β := β)
      (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t)
      (g := g) (RR := RR) (ps := ps) (pt := pt) n Ew E E i_s i_t)
    iapply (uPred_fupd_mono (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n Ew E E
      iprop(P ∗ ((P : iProp «Σ») -∗ sim (Ew, E) g RR ps pt i_s i_t))
      (sim (Ew, E) g RR ps pt i_s i_t) BI.wand_elim_right)
    iapply (uPred_fupd_frame_r (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      n Ew E E P iprop((P : iProp «Σ») -∗ sim (Ew, E) g RR ps pt i_s i_t))
    isplitl [P]
    · iexact P
    · iexact SIM

/-! Primitive simulation rules. -/

@[rocq_alias wsim_isim]
theorem wsim_isim
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    sim ((∅, ∅) : CoPset × CoPset) g RR ps pt i_s i_t ⊢
    iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      ((∅, ∅) : CoPset × CoPset) -∗
      isim (ctx := contextuality.open) (fl_src := fl_s) (fl_tgt := fl_t)
        (Ist := Ist) g RR ps pt i_s i_t) := by
  rw [wsim_eq]

@[rocq_alias isim_wsim]
theorem isim_wsim
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      ((∅, ∅) : CoPset × CoPset) -∗
      isim (ctx := contextuality.open) (fl_src := fl_s) (fl_tgt := fl_t)
        (Ist := Ist) g RR ps pt i_s i_t) ⊢
    sim ((∅, ∅) : CoPset × CoPset) g RR ps pt i_s i_t := by
  rw [wsim_eq]

@[rocq_alias wsim_unfold]
theorem wsim_unfold (Ew E : CoPset)
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (Ew, E) -∗
      sim ((∅, ∅) : CoPset × CoPset) g RR ps pt i_s i_t) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (Ew, E)
      g R_s R_t RR ps pt i_s i_t := by
  rw [wsim_eq]
  iintro SIM PRE
  ihave ⟨PRE, PRE'⟩ := winv_split_empty (Γ := Γ) («Σ» := «Σ»)
    (α := α) (β := β) (Ew, E) $$ PRE
  iapply SIM $$ PRE PRE'

@[rocq_alias wsim_fold]
theorem wsim_fold (Ew E : CoPset)
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (Ew, E) ∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (Ew, E)
        g R_s R_t RR ps pt i_s i_t) ⊢
    sim ((∅, ∅) : CoPset × CoPset) g RR ps pt i_s i_t := by
  rw [wsim_eq]
  iintro ⟨PRE, SIM⟩ _
  iapply SIM $$ PRE

end WSIM

section WSIM_DERIVED

universe ug rs rt

variable {Γ : HRA.{ug+1}}
variable {«Σ» : GRA.{ug+1}}
variable {α : GAT.t.{ug+1}} {β : GATIntp.t (iProp «Σ») α}
variable {τ : TypG.t.{ug+1}}
variable [_S : subHG Γ «Σ»] [_I : invGS Γ «Σ» α]
variable [crisG0 : crisG Γ «Σ» α β τ]
variable [STATE : stateGS «Σ»]

@[rocq_alias wsim_consequence]
theorem wsim_consequence
    (fl_s fl_t : GMap fname (Option (fbody.{ug} «Σ»)))
    (Ist : iProp «Σ»)
    (Ep : CoPset × CoPset)
    (g : isim_rel.{ug,rs,rt} «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (PP QQ : retr_type.{ug,rs,rt} «Σ» Rs Rt)
    (ps pt : Bool)
    (i_s : itree (crisE.{ug} «Σ») Rs)
    (i_t : itree (crisE.{ug} «Σ») Rt) :
    iprop((∀ r_src r_tgt, PP r_src r_tgt -∗ QQ r_src r_tgt) ∗
      wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g
        Rs Rt PP ps pt i_s i_t) ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g
      Rs Rt QQ ps pt i_s i_t := by
  iintro ⟨LE, SIM⟩
  iapply (wsim_mono (Γ := Γ) (α := α) (β := β)
    (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist) (R_s := Rs) (R_t := Rt)
    (Ep := Ep) (g := g) (RR := QQ) (ps := ps) (pt := pt)
    (RR0 := fun r_src r_tgt =>
      iprop((∀ r_src r_tgt, PP r_src r_tgt -∗ QQ r_src r_tgt) ∗
        PP r_src r_tgt)) i_s i_t)
  · intro r_s r_t
    iintro ⟨LE, H⟩
    ispecialize LE $$ %r_s %r_t
    iapply LE $$ H
  · iapply (wsim_frame (Γ := Γ) (α := α) (β := β)
      (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist) (R_s := Rs) (R_t := Rt)
      (Ep := Ep) (g := g) (RR := PP) (ps := ps) (pt := pt)
      iprop(∀ r_src r_tgt, PP r_src r_tgt -∗ QQ r_src r_tgt) i_s i_t)
    isplitl [LE]
    · iexact LE
    · iexact SIM

@[rocq_alias wsim_bind_strong]
theorem wsim_bind_strong
    (fl_s fl_t : GMap fname (Option (fbody.{ug} «Σ»)))
    (Ist : iProp «Σ»)
    {R_s : Type rs} {R_t : Type rt} {Qs : Type rs} {Qt : Type rt}
    (E1 E2 : CoPset)
    (g : isim_rel.{ug,rs,rt} «Σ»)
    (RR : retr_type.{ug,rs,rt} «Σ» R_s R_t)
    (ps pt : Bool)
    (i_s : itree (crisE.{ug} «Σ») Qs)
    (i_t : itree (crisE.{ug} «Σ») Qt)
    (k_s : Qs → itree (crisE.{ug} «Σ») R_s)
    (k_t : Qt → itree (crisE.{ug} «Σ») R_t) :
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2) g Qs Qt
      (fun ret_src ret_tgt =>
        iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (E1, E2) ∗
          wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2)
            g R_s R_t RR false false (k_s ret_src) (k_t ret_tgt)))
      ps pt i_s i_t ⊢
    wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2)
      g R_s R_t RR ps pt
      (r_s <- i_s ;; k_s r_s) (r_t <- i_t ;; k_t r_t) := by
  iintro SIM
  iapply (wsim_bind (Γ := Γ) (α := α) (β := β)
    (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t)
    (Ep := (E1, E2)) (g := g) (RR := RR) (ps := ps) (pt := pt)
    (QQ := fun ret_src ret_tgt =>
      iprop(winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (E1, E2) ∗
        wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist (E1, E2)
          g R_s R_t RR false false (k_s ret_src) (k_t ret_tgt)))
    i_s i_t k_s k_t)
  isplitl [SIM]
  · iexact SIM
  · iintro %ret_src %ret_tgt H
    iapply (wsim_fold (Γ := Γ) (α := α) (β := β)
      (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t)
      (g := g) (RR := RR) (ps := false) (pt := false) E1 E2
      (k_s ret_src) (k_t ret_tgt))
    iexact H

end WSIM_DERIVED

/-! Lemmas for prophecies. -/

section FancyReal

universe ug rs rt u

variable {Γ : HRA.{ug+1}}
variable {«Σ» : GRA.{ug+1}}
variable {α : GAT.t.{ug+1}} {β : GATIntp.t (iProp «Σ») α}
variable {τ : TypG.t.{ug+1}}
variable [_S : subHG Γ «Σ»] [_I : invGS Γ «Σ» α]
variable [crisG0 : crisG Γ «Σ» α β τ]
variable [STATE : stateGS «Σ»]

variable (fl_s fl_t : GMap fname (Option (fbody.{ug} «Σ»)))
variable (Ist : iProp «Σ»)
variable (R_s : Type rs) (R_t : Type rt)
variable (Ep : CoPset × CoPset)
variable (g : isim_rel.{ug,rs,rt} «Σ»)
variable (RR : retr_type.{ug,rs,rt} «Σ» R_s R_t)
variable (ps pt : Bool)

local notation "sim" Ep:arg g:arg RR:arg ps:arg pt:arg i_s:arg i_t:arg =>
  wsim (Γ := Γ) (α := α) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt i_s i_t

/-! Precise pre- and postconditions. -/

@[rocq_alias wsim_ru_src_advanced_general]
theorem wsim_ru_src_advanced_general
    (pp : iProp «Σ» → iProp «Σ» → Prop)
    (k_s : Unit → itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    iprop(∃ (I P : iProp «Σ»), I ∗ precise P ∗
      (∀ pre post, ⌜pp pre post⌝ →
        ∃ T : iProp «Σ»,
          (I -∗ winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) Ep -∗
            pre -∗ □ T) ∗
          (□ T -∗ pre ==∗ P ∗ post)) ∗
      (I -∗ P -∗ sim Ep g RR true pt (k_s ()) i_t)) ⊢
    sim Ep g RR ps pt (u <- RealUpdate («Σ» := «Σ») pp ;; k_s u) i_t := by
  rw [wsim_eq]
  iintro ⟨%I, %P, I, Pre, Hsplit, Hsim⟩ W
  iapply isim_ru_src_advanced_general
  iexists iprop(I ∗ winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) Ep), P
  isplitl [I W]
  · isplitl [I]
    · iexact I
    · iexact W
  isplitl [Pre]
  · iexact Pre
  isplitl [Hsplit]
  · iintro %pre %post %VS
    ihave Hcase := Hsplit $$ %pre %post
    ihave ⟨%T, H, Hupd⟩ : iprop(∃ T : iProp «Σ»,
        (I -∗ winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) Ep -∗
          pre -∗ □ T) ∗
        (□ T -∗ pre ==∗ P ∗ post)) $$ [Hcase]
    · iapply Hcase
      ipure_intro
      exact VS
    iexists T
    isplitl [H]
    · iintro ⟨I, W⟩ Hpre
      iapply H $$ I W Hpre
    · iexact Hupd
  · iintro ⟨I, W⟩ P
    iapply Hsim $$ I P W

@[rocq_alias wsim_ru_src_advanced]
theorem wsim_ru_src_advanced {X : Type u}
    (pre post : X → iProp «Σ»)
    (k_s : Unit → itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    iprop(∃ (I P : iProp «Σ»), I ∗ precise P ∗
      (∀ x, ∃ T : iProp «Σ»,
        (I -∗ winv (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) Ep -∗
          pre x -∗ □ T) ∗
        (□ T -∗ pre x ==∗ P ∗ post x)) ∗
      (I -∗ P -∗ sim Ep g RR true pt (k_s ()) i_t)) ⊢
    sim Ep g RR ps pt
      (u <- RealUpdate («Σ» := «Σ») (idx_to_rel pre post) ;; k_s u) i_t := by
  iintro ⟨%I, %P, I, Pre, Hsplit, Hsim⟩
  iapply (wsim_ru_src_advanced_general (Γ := Γ) (α := α) (β := β)
    (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t)
    (Ep := Ep) (g := g) (RR := RR) (ps := ps) (pt := pt)
    (idx_to_rel pre post) k_s i_t)
  iexists I, P
  isplitl [I]
  · iexact I
  isplitl [Pre]
  · iexact Pre
  isplitl [Hsplit]
  · iintro %P0 %Q0 %VS
    rcases VS with ⟨x, hP, hQ⟩
    subst P0
    subst Q0
    ispecialize Hsplit $$ %x
    iexact Hsplit
  · iexact Hsim

@[rocq_alias wsim_ru_src_general]
theorem wsim_ru_src_general
    (pp : iProp «Σ» → iProp «Σ» → Prop)
    (k_s : Unit → itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    iprop(∃ P : iProp «Σ», precise P ∗
      (∀ pre post, ⌜pp pre post⌝ → pre ==∗ P ∗ post) ∗
      (P -∗ sim Ep g RR true pt (k_s ()) i_t)) ⊢
    sim Ep g RR ps pt (u <- RealUpdate («Σ» := «Σ») pp ;; k_s u) i_t := by
  rw [wsim_eq]
  iintro ⟨%P, Hprecise, Hsplit, Hsim⟩ W
  iapply isim_ru_src_general
  iexists P
  isplitl [Hprecise]
  · iexact Hprecise
  isplitl [Hsplit]
  · iexact Hsplit
  · iintro P
    iapply Hsim $$ P W

@[rocq_alias wsim_ru_src]
theorem wsim_ru_src {X : Type u}
    (pre post : X → iProp «Σ»)
    (k_s : Unit → itree (crisE.{ug} «Σ») R_s)
    (i_t : itree (crisE.{ug} «Σ») R_t) :
    iprop(∃ P : iProp «Σ», precise P ∗
      (∀ x, pre x ==∗ P ∗ post x) ∗
      (P -∗ sim Ep g RR true pt (k_s ()) i_t)) ⊢
    sim Ep g RR ps pt
      (u <- RealUpdate («Σ» := «Σ») (idx_to_rel pre post) ;; k_s u) i_t := by
  iintro ⟨%P, Hprecise, Hsplit, Hsim⟩
  iapply (wsim_ru_src_general (Γ := Γ) (α := α) (β := β)
    (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t)
    (Ep := Ep) (g := g) (RR := RR) (ps := ps) (pt := pt)
    (idx_to_rel pre post) k_s i_t)
  iexists P
  isplitl [Hprecise]
  · iexact Hprecise
  isplitl [Hsplit]
  · iintro %P0 %Q0 %VS
    rcases VS with ⟨x, hP, hQ⟩
    subst P0
    subst Q0
    ispecialize Hsplit $$ %x
    iexact Hsplit
  · iexact Hsim

@[rocq_alias wsim_ru_tgt_general]
theorem wsim_ru_tgt_general
    (pp : iProp «Σ» → iProp «Σ» → Prop)
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (k_t : Unit → itree (crisE.{ug} «Σ») R_t) :
    iprop(∀ (pr : GRAUR «Σ»),
      (∀ pre post, ⌜pp pre post⌝ → pre ==∗ Own pr ∗ post) -∗
      sim Ep g RR ps true i_s
        (msim_assume_res_tgt pr (fun _ : EventUnit.{ug} => k_t ()))) ⊢
    sim Ep g RR ps pt i_s (u <- RealUpdate («Σ» := «Σ») pp ;; k_t u) := by
  rw [wsim_eq]
  iintro H W
  iapply isim_ru_tgt_general
  iintro %pr U
  ispecialize H $$ %pr
  iapply H $$ U W

@[rocq_alias wsim_ru_tgt]
theorem wsim_ru_tgt {X : Type u}
    (pre post : X → iProp «Σ»)
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (k_t : Unit → itree (crisE.{ug} «Σ») R_t) :
    iprop(∀ (pr : GRAUR «Σ»),
      (∀ x, pre x ==∗ Own pr ∗ post x) -∗
      sim Ep g RR ps true i_s
        (msim_assume_res_tgt pr (fun _ : EventUnit.{ug} => k_t ()))) ⊢
    sim Ep g RR ps pt i_s
      (u <- RealUpdate («Σ» := «Σ») (idx_to_rel pre post) ;; k_t u) := by
  iintro H
  iapply (wsim_ru_tgt_general (Γ := Γ) (α := α) (β := β)
    (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t)
    (Ep := Ep) (g := g) (RR := RR) (ps := ps) (pt := pt)
    (idx_to_rel pre post) i_s k_t)
  iintro %pr A
  ispecialize H $$ %pr
  iapply H
  iintro %x Hpre
  ispecialize A $$ %(pre x) %(post x)
  iapply A
  · ipure_intro
    exact ⟨x, rfl, rfl⟩
  · iexact Hpre

@[rocq_alias wsim_ru_tgt_simple_general]
theorem wsim_ru_tgt_simple_general
    (pp : iProp «Σ» → iProp «Σ» → Prop)
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (k_t : Unit → itree (crisE.{ug} «Σ») R_t) :
    iprop(∃ pre post : iProp «Σ», ⌜pp pre post⌝ ∗ pre ∗
      (post -∗ sim Ep g RR ps true i_s (k_t ()))) ⊢
    sim Ep g RR ps pt i_s (u <- RealUpdate («Σ» := «Σ») pp ;; k_t u) := by
  rw [wsim_eq]
  iintro ⟨%pre, %post, %VS, Hpre, Hsim⟩ W
  iapply isim_ru_tgt_simple_general
  iexists pre, post
  isplitl []
  · ipure_intro
    exact VS
  isplitl [Hpre]
  · iexact Hpre
  · iintro Hpost
    iapply Hsim $$ Hpost W

@[rocq_alias wsim_ru_tgt_simple]
theorem wsim_ru_tgt_simple {X : Type u}
    (pre post : X → iProp «Σ»)
    (i_s : itree (crisE.{ug} «Σ») R_s)
    (k_t : Unit → itree (crisE.{ug} «Σ») R_t) :
    iprop(∃ x, pre x ∗ (post x -∗ sim Ep g RR ps true i_s (k_t ()))) ⊢
    sim Ep g RR ps pt i_s
      (u <- RealUpdate («Σ» := «Σ») (idx_to_rel pre post) ;; k_t u) := by
  iintro ⟨%x, Hpre, Hsim⟩
  iapply (wsim_ru_tgt_simple_general (Γ := Γ) (α := α) (β := β)
    (fl_s := fl_s) (fl_t := fl_t) (Ist := Ist) (R_s := R_s) (R_t := R_t)
    (Ep := Ep) (g := g) (RR := RR) (ps := ps) (pt := pt)
    (idx_to_rel pre post) i_s k_t)
  iexists pre x, post x
  isplitl []
  · ipure_intro
    exact ⟨x, rfl, rfl⟩
  isplitl [Hpre]
  · iexact Hpre
  · iexact Hsim

end FancyReal

end CRIS
