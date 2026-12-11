/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Simulations.MSim.MSimCommon
public import CRIS.Common.StatePredicate
public import Paco.gpaco8
public import Paco.gpacotac
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Module simulation

Lean port of `theories/simulations/msim/MSim.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std
open Paco
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

section HSUPD

universe g

variable {«Σ» : GRA.{g+1}}

/-- Host-side update closure used by `_msim`. -/
@[rocq_alias hsupd]
def hsupd (P : GRAUR «Σ» -> Prop) : GRAUR «Σ» -> Prop :=
  fun fmr => ✓ fmr -> ∃ fmr0, P fmr0 ∧ ((Own fmr : iProp «Σ») ⊢ iprop(|==> Own fmr0))

@[rocq_alias hsupd_mon]
theorem hsupd_mon (P Q : GRAUR «Σ» -> Prop) (r : GRAUR «Σ»)
    (IN : hsupd P r) (LE : P <1= Q) : hsupd Q r := by
  intro wf
  rcases IN wf with ⟨r0, hp, hupd⟩
  exact ⟨r0, LE r0 hp, hupd⟩

@[rocq_alias hsupd_incl]
theorem hsupd_incl (P : GRAUR «Σ» -> Prop) : P <1= hsupd P := by
  intro r hp wf
  exact ⟨r, hp, BIUpdate.intro⟩

@[rocq_alias hsupd_merge]
theorem hsupd_merge (P : GRAUR «Σ» -> Prop) (r : GRAUR «Σ»)
    (REL : hsupd (hsupd P) r) : hsupd P r := by
  intro wf
  rcases REL wf with ⟨r1, hinner, hupd1⟩
  have wf1 : ✓ r1 := Own_wand_valid hupd1 wf
  rcases hinner wf1 with ⟨r0, hp, hupd2⟩
  refine ⟨r0, hp, ?_⟩
  exact hupd1.trans ((BIUpdate.mono hupd2).trans BIUpdate.trans)

@[rocq_alias hsupd_update]
theorem hsupd_update (P : GRAUR «Σ» -> Prop) (r r' : GRAUR «Σ»)
    (IN : hsupd P r) (UPD : r' ~~>₀ r) : hsupd P r' := by
  intro wfr'
  have wfr : ✓ r := Own_wand_valid (Own_Upd UPD) wfr'
  rcases IN wfr with ⟨r0, hp, hupd⟩
  refine ⟨r0, hp, ?_⟩
  exact (Own_Upd UPD).trans ((BIUpdate.mono hupd).trans BIUpdate.trans)

@[rocq_alias hsupd_extends]
theorem hsupd_extends (P : GRAUR «Σ» -> Prop) (r r' : GRAUR «Σ»)
    (IN : hsupd P r) (UPD : r ≼ r') : hsupd P r' :=
  hsupd_update P r r' IN (Update.included UPD)

@[rocq_alias hsupd_wf]
theorem hsupd_wf (P : GRAUR «Σ» -> Prop) (r : GRAUR «Σ»)
    (IN : ✓ r -> hsupd P r) : hsupd P r := by
  intro wf
  exact IN wf wf

end HSUPD

abbrev msim_rel.{g,rs,rt} («Σ» : GRA.{g+1}) :=
  (Rs : Type rs) -> (Rt : Type rt) -> retr_type.{g,rs,rt} «Σ» Rs Rt ->
    msim_type.{g,rs,rt} «Σ» Rs Rt

section MSIM

universe g rs rt

variable {«Σ» : GRA.{g+1}}
variable [stateGS «Σ»]
variable (ctx : contextuality)
variable (fl_src : GMap fname (Option (fbody.{g} «Σ»)))
variable (fl_tgt : GMap fname (Option (fbody.{g} «Σ»)))
variable (Ist : iProp «Σ»)

def msim_call_src {R : Type r}
    (fn : String) (varg : Any.t.{g})
    (k : Any.t.{g} -> itree (crisE.{g} «Σ») R) :
    itree (crisE.{g} «Σ») R :=
  vret <- trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
    Any.t.{g} (callE.Call fn varg) ;;
  k vret

def msim_call_tgt {R : Type r}
    (fn : String) (varg : Any.t.{g})
    (k : Any.t.{g} -> itree (crisE.{g} «Σ») R) :
    itree (crisE.{g} «Σ») R :=
  vret <- trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
    Any.t.{g} (callE.Call fn varg) ;;
  k vret

def msim_spawn_src {R : Type r}
    (fn : String) (varg : Any.t.{g})
    (k : EventNat.{g} -> itree (crisE.{g} «Σ») R) :
    itree (crisE.{g} «Σ») R :=
  tid <- trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
    EventNat.{g} (callE.Spawn fn varg) ;;
  k tid

def msim_spawn_tgt {R : Type r}
    (fn : String) (varg : Any.t.{g})
    (k : EventNat.{g} -> itree (crisE.{g} «Σ») R) :
    itree (crisE.{g} «Σ») R :=
  tid <- trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
    EventNat.{g} (callE.Spawn fn varg) ;;
  k tid

def msim_yield_src {R : Type r}
    (tid : Nat) (k : EventUnit.{g} -> itree (crisE.{g} «Σ») R) :
    itree (crisE.{g} «Σ») R :=
  u <- trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
    EventUnit.{g} (callE.Yield tid) ;;
  k u

def msim_yield_tgt {R : Type r}
    (tid : Nat) (k : EventUnit.{g} -> itree (crisE.{g} «Σ») R) :
    itree (crisE.{g} «Σ») R :=
  u <- trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
    EventUnit.{g} (callE.Yield tid) ;;
  k u

def msim_gettid_src {R : Type r}
    (k : EventNat.{g} -> itree (crisE.{g} «Σ») R) :
    itree (crisE.{g} «Σ») R :=
  tid <- trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
    EventNat.{g} callE.GetTid ;;
  k tid

def msim_gettid_tgt {R : Type r}
    (k : EventNat.{g} -> itree (crisE.{g} «Σ») R) :
    itree (crisE.{g} «Σ») R :=
  tid <- trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
    EventNat.{g} callE.GetTid ;;
  k tid

def msim_io_src {R : Type r} {I O : Type (g+1)}
    (fn : String) (varg : I) (k : O -> itree (crisE.{g} «Σ») R) :
    itree (crisE.{g} «Σ») R :=
  vret <- trigger (E := coreE.{g}) (F := crisE.{g} «Σ») O
    (coreE.IO (O := I) (I := O) fn varg) ;;
  k vret

def msim_io_tgt {R : Type r} {I O : Type (g+1)}
    (fn : String) (varg : I) (k : O -> itree (crisE.{g} «Σ») R) :
    itree (crisE.{g} «Σ») R :=
  vret <- trigger (E := coreE.{g}) (F := crisE.{g} «Σ») O
    (coreE.IO (O := I) (I := O) fn varg) ;;
  k vret

def msim_choose_src {R : Type r}
    (X : Type (g+1)) (k : X -> itree (crisE.{g} «Σ») R) :
    itree (crisE.{g} «Σ») R :=
  x <- trigger (E := coreE.{g}) (F := crisE.{g} «Σ») X (coreE.Choose X) ;;
  k x

def msim_choose_tgt {R : Type r}
    (X : Type (g+1)) (k : X -> itree (crisE.{g} «Σ») R) :
    itree (crisE.{g} «Σ») R :=
  x <- trigger (E := coreE.{g}) (F := crisE.{g} «Σ») X (coreE.Choose X) ;;
  k x

def msim_take_src {R : Type r}
    (X : Type (g+1)) (k : X -> itree (crisE.{g} «Σ») R) :
    itree (crisE.{g} «Σ») R :=
  x <- trigger (E := coreE.{g}) (F := crisE.{g} «Σ») X (coreE.Take X) ;;
  k x

def msim_take_tgt {R : Type r}
    (X : Type (g+1)) (k : X -> itree (crisE.{g} «Σ») R) :
    itree (crisE.{g} «Σ») R :=
  x <- trigger (E := coreE.{g}) (F := crisE.{g} «Σ») X (coreE.Take X) ;;
  k x

def msim_sput_src {R : Type r}
    (k : key) (v : Any.t.{g})
    (ktr : EventUnit.{g} -> itree (crisE.{g} «Σ») R) :
    itree (crisE.{g} «Σ») R :=
  u <- trigger (E := pgE.{g}) (F := crisE.{g} «Σ»)
    EventUnit.{g} (pgE.SPut k v) ;;
  ktr u

def msim_sput_tgt {R : Type r}
    (k : key) (v : Any.t.{g})
    (ktr : EventUnit.{g} -> itree (crisE.{g} «Σ») R) :
    itree (crisE.{g} «Σ») R :=
  u <- trigger (E := pgE.{g}) (F := crisE.{g} «Σ»)
    EventUnit.{g} (pgE.SPut k v) ;;
  ktr u

def msim_sget_src {R : Type r}
    (k : key) (ktr : Any.t.{g} -> itree (crisE.{g} «Σ») R) :
    itree (crisE.{g} «Σ») R :=
  v <- trigger (E := pgE.{g}) (F := crisE.{g} «Σ»)
    Any.t.{g} (pgE.SGet k) ;;
  ktr v

def msim_sget_tgt {R : Type r}
    (k : key) (ktr : Any.t.{g} -> itree (crisE.{g} «Σ») R) :
    itree (crisE.{g} «Σ») R :=
  v <- trigger (E := pgE.{g}) (F := crisE.{g} «Σ»)
    Any.t.{g} (pgE.SGet k) ;;
  ktr v

def msim_assume_src {R : Type r}
    (P : iProp «Σ») (k : EventUnit.{g} -> itree (crisE.{g} «Σ») R) :
    itree (crisE.{g} «Σ») R :=
  u <- trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
    EventUnit.{g} (agE.Assume P) ;;
  k u

def msim_assume_tgt {R : Type r}
    (P : iProp «Σ») (k : EventUnit.{g} -> itree (crisE.{g} «Σ») R) :
    itree (crisE.{g} «Σ») R :=
  u <- trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
    EventUnit.{g} (agE.Assume P) ;;
  k u

def msim_assume_res_src {R : Type r}
    (fmr : GRAUR «Σ») (k : EventUnit.{g} -> itree (crisE.{g} «Σ») R) :
    itree (crisE.{g} «Σ») R :=
  u <- trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
    EventUnit.{g} (agE.AssumeRes fmr) ;;
  k u

def msim_assume_res_tgt {R : Type r}
    (fmr : GRAUR «Σ») (k : EventUnit.{g} -> itree (crisE.{g} «Σ») R) :
    itree (crisE.{g} «Σ») R :=
  u <- trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
    EventUnit.{g} (agE.AssumeRes fmr) ;;
  k u

def msim_guarantee_src {R : Type r}
    (P : iProp «Σ») (k : EventUnit.{g} -> itree (crisE.{g} «Σ») R) :
    itree (crisE.{g} «Σ») R :=
  u <- trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
    EventUnit.{g} (agE.Guarantee P) ;;
  k u

def msim_guarantee_tgt {R : Type r}
    (P : iProp «Σ») (k : EventUnit.{g} -> itree (crisE.{g} «Σ») R) :
    itree (crisE.{g} «Σ») R :=
  u <- trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ»)
    EventUnit.{g} (agE.Guarantee P) ;;
  k u

-- The proof mode matches simulation rules against the underlying events.
attribute [instance_reducible]
    msim_call_src msim_call_tgt msim_spawn_src msim_spawn_tgt
    msim_yield_src msim_yield_tgt msim_gettid_src msim_gettid_tgt
    msim_io_src msim_io_tgt msim_choose_src msim_choose_tgt
    msim_take_src msim_take_tgt msim_sput_src msim_sput_tgt
    msim_sget_src msim_sget_tgt msim_assume_src msim_assume_tgt
    msim_assume_res_src msim_assume_res_tgt msim_guarantee_src msim_guarantee_tgt

/-! ## One-step module simulation -/

@[rocq_alias _msim']
inductive _msim'
    (msimc : msim_rel.{g,rs,rt} «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (msimi : msim_type.{g,rs,rt} «Σ» Rs Rt) :
    msim_type.{g,rs,rt} «Σ» Rs Rt where
  | msim_ret
      (MSIM_RET : True)
      (ps pt : Bool) (fmr : GRAUR «Σ»)
      (v_src : Rs) (v_tgt : Rt)
      («RET» : (Own fmr : iProp «Σ») ⊢ iprop(|==> RR v_src v_tgt)) :
      _msim' msimc RR msimi ps pt
        (Ret (E := crisE.{g} «Σ») v_src)
        (Ret (E := crisE.{g} «Σ») v_tgt) fmr
  | msim_call
      (MSIM_CALL : True)
      (ps pt : Bool) (fmr : GRAUR «Σ»)
      (fn : String) (varg : Any.t.{g})
      (k_src : Any.t.{g} -> itree (crisE.{g} «Σ») Rs)
      (k_tgt : Any.t.{g} -> itree (crisE.{g} «Σ») Rt)
      (FR : iProp «Σ»)
      (INV : (Own fmr : iProp «Σ») ⊢ iprop(|==> (Ist ∗ FR)))
      (K : ∀ vret fmr0,
        ✓ fmr0 ->
        ((Own fmr0 : iProp «Σ») ⊢ iprop(|==> (Ist ∗ FR))) ->
          msimi true true (k_src vret) (k_tgt vret) fmr0) :
      _msim' msimc RR msimi ps pt
        (msim_call_src (fn := fn) (varg := varg) k_src)
        (msim_call_tgt (fn := fn) (varg := varg) k_tgt) fmr
  | msim_io
      (MSIM_IO : True)
      (ps pt : Bool) (fmr : GRAUR «Σ»)
      (I O : Type (g+1)) (fn : String) (varg : I)
      (k_src : O -> itree (crisE.{g} «Σ») Rs)
      (k_tgt : O -> itree (crisE.{g} «Σ») Rt)
      (K : ∀ vret : O, msimi true true (k_src vret) (k_tgt vret) fmr) :
      _msim' msimc RR msimi ps pt
        (msim_io_src (I := I) (O := O) (fn := fn) (varg := varg) k_src)
        (msim_io_tgt (I := I) (O := O) (fn := fn) (varg := varg) k_tgt) fmr
  | msim_inline_src
      (MSIM_INLINE_SRC : True)
      (ps pt : Bool) (fmr : GRAUR «Σ»)
      (fn : String) (f : fbody.{g} «Σ»)
      (varg : Any.t.{g})
      (k_src : Any.t.{g} -> itree (crisE.{g} «Σ») Rs)
      (i_tgt : itree (crisE.{g} «Σ») Rt)
      (FUN : PartialMap.get? fl_src (fname.funid fn) = some (some f))
      (K : msimi true pt
        (ret <- f varg ;; Tau (k_src ret))
        i_tgt fmr) :
      _msim' msimc RR msimi ps pt
        (msim_call_src (fn := fn) (varg := varg) k_src)
        i_tgt fmr
  | msim_inline_tgt
      (MSIM_INLINE_TGT : True)
      (ps pt : Bool) (fmr : GRAUR «Σ»)
      (fn : String) (f : fbody.{g} «Σ»)
      (varg : Any.t.{g})
      (i_src : itree (crisE.{g} «Σ») Rs)
      (k_tgt : Any.t.{g} -> itree (crisE.{g} «Σ») Rt)
      (FUN : PartialMap.get? fl_tgt (fname.funid fn) = some (some f))
      (K : msimi ps true i_src
        (ret <- f varg ;; Tau (k_tgt ret)) fmr) :
      _msim' msimc RR msimi ps pt
        i_src
        (msim_call_tgt (fn := fn) (varg := varg) k_tgt) fmr
  | msim_tau_src
      (MSIM_TAU_SRC : True)
      (ps pt : Bool) (fmr : GRAUR «Σ»)
      (i_src : itree (crisE.{g} «Σ») Rs)
      (i_tgt : itree (crisE.{g} «Σ») Rt)
      (K : msimi true pt i_src i_tgt fmr) :
      _msim' msimc RR msimi ps pt (Tau i_src) i_tgt fmr
  | msim_tau_tgt
      (MSIM_TAU_TGT : True)
      (ps pt : Bool) (fmr : GRAUR «Σ»)
      (i_src : itree (crisE.{g} «Σ») Rs)
      (i_tgt : itree (crisE.{g} «Σ») Rt)
      (K : msimi ps true i_src i_tgt fmr) :
      _msim' msimc RR msimi ps pt i_src (Tau i_tgt) fmr
  | msim_choose_src
      (MSIM_CHOOSE_SRC : True)
      (ps pt : Bool) (fmr : GRAUR «Σ»)
      (X : Type (g+1)) (x : X)
      (k_src : X -> itree (crisE.{g} «Σ») Rs)
      (i_tgt : itree (crisE.{g} «Σ») Rt)
      (K : msimi true pt (k_src x) i_tgt fmr) :
      _msim' msimc RR msimi ps pt
        (msim_choose_src (X := X) k_src) i_tgt fmr
  | msim_choose_tgt
      (MSIM_CHOOSE_TGT : True)
      (ps pt : Bool) (fmr : GRAUR «Σ»)
      (X : Type (g+1))
      (i_src : itree (crisE.{g} «Σ») Rs)
      (k_tgt : X -> itree (crisE.{g} «Σ») Rt)
      (K : ∀ x : X, msimi ps true i_src (k_tgt x) fmr) :
      _msim' msimc RR msimi ps pt
        i_src (msim_choose_tgt (X := X) k_tgt) fmr
  | msim_take_src
      (MSIM_TAKE_SRC : True)
      (ps pt : Bool) (fmr : GRAUR «Σ»)
      (X : Type (g+1))
      (k_src : X -> itree (crisE.{g} «Σ») Rs)
      (i_tgt : itree (crisE.{g} «Σ») Rt)
      (K : ∀ x : X, msimi true pt (k_src x) i_tgt fmr) :
      _msim' msimc RR msimi ps pt
        (msim_take_src (X := X) k_src) i_tgt fmr
  | msim_take_tgt
      (MSIM_TAKE_TGT : True)
      (ps pt : Bool) (fmr : GRAUR «Σ»)
      (X : Type (g+1)) (x : X)
      (i_src : itree (crisE.{g} «Σ») Rs)
      (k_tgt : X -> itree (crisE.{g} «Σ») Rt)
      (K : msimi ps true i_src (k_tgt x) fmr) :
      _msim' msimc RR msimi ps pt
        i_src (msim_take_tgt (X := X) k_tgt) fmr
  | msim_sput_src
      (MSIM_SPUT_SRC : True)
      (ps pt : Bool) (fmr : GRAUR «Σ») (FMR : iProp «Σ»)
      (k_src : EventUnit.{g} -> itree (crisE.{g} «Σ») Rs)
      (i_tgt : itree (crisE.{g} «Σ») Rt)
      (k : key) (v v' : Any.t.{g})
      (CUR : (Own fmr : iProp «Σ») ⊢ iprop(|==> ((k ↦src v) ∗ FMR)))
      (K : ∀ fmr0,
        ✓ fmr0 ->
        ((Own fmr0 : iProp «Σ») ⊢ iprop(|==> ((k ↦src v') ∗ FMR))) ->
          msimi true pt (k_src PUnit.unit) i_tgt fmr0) :
      _msim' msimc RR msimi ps pt
        (msim_sput_src k v' k_src) i_tgt fmr
  | msim_sput_tgt
      (MSIM_SPUT_TGT : True)
      (ps pt : Bool) (fmr : GRAUR «Σ») (FMR : iProp «Σ»)
      (i_src : itree (crisE.{g} «Σ») Rs)
      (k_tgt : EventUnit.{g} -> itree (crisE.{g} «Σ») Rt)
      (k : key) (v v' : Any.t.{g})
      (CUR : (Own fmr : iProp «Σ») ⊢ iprop(|==> ((k ↦tgt v) ∗ FMR)))
      (K : ∀ fmr0,
        ✓ fmr0 ->
        ((Own fmr0 : iProp «Σ») ⊢ iprop(|==> ((k ↦tgt v') ∗ FMR))) ->
          msimi ps true i_src (k_tgt PUnit.unit) fmr0) :
      _msim' msimc RR msimi ps pt
        i_src (msim_sput_tgt k v' k_tgt) fmr
  | msim_sget_src
      (MSIM_SGET_SRC : True)
      (ps pt : Bool) (fmr : GRAUR «Σ») (FMR : iProp «Σ»)
      (k_src : Any.t.{g} -> itree (crisE.{g} «Σ») Rs)
      (i_tgt : itree (crisE.{g} «Σ») Rt)
      (k : key) (v : Any.t.{g})
      (CUR : (Own fmr : iProp «Σ») ⊢ iprop(|==> ((k ↦src v) ∗ FMR)))
      (K : ∀ fmr0,
        ✓ fmr0 ->
        ((Own fmr0 : iProp «Σ») ⊢ iprop(|==> ((k ↦src v) ∗ FMR))) ->
          msimi true pt (k_src v) i_tgt fmr0) :
      _msim' msimc RR msimi ps pt
        (msim_sget_src k k_src) i_tgt fmr
  | msim_sget_tgt
      (MSIM_SGET_TGT : True)
      (ps pt : Bool) (fmr : GRAUR «Σ») (FMR : iProp «Σ»)
      (i_src : itree (crisE.{g} «Σ») Rs)
      (k_tgt : Any.t.{g} -> itree (crisE.{g} «Σ») Rt)
      (k : key) (v : Any.t.{g})
      (CUR : (Own fmr : iProp «Σ») ⊢ iprop(|==> ((k ↦tgt v) ∗ FMR)))
      (K : ∀ fmr0,
        ✓ fmr0 ->
        ((Own fmr0 : iProp «Σ») ⊢ iprop(|==> ((k ↦tgt v) ∗ FMR))) ->
          msimi ps true i_src (k_tgt v) fmr0) :
      _msim' msimc RR msimi ps pt
        i_src (msim_sget_tgt k k_tgt) fmr
  | msim_sput_src_uninit
      (MSIM_SPUT_SRC_UNINIT : True)
      (ps pt : Bool) (fmr : GRAUR «Σ») (FMR : iProp «Σ»)
      (k_src : EventUnit.{g} -> itree (crisE.{g} «Σ») Rs)
      (i_tgt : itree (crisE.{g} «Σ») Rt)
      (k : key) (v' : Any.t.{g})
      (CUR : (Own fmr : iProp «Σ») ⊢ iprop(|==> (uninit_src k ∗ FMR)))
      (K : ∀ fmr0,
        ✓ fmr0 ->
        ((Own fmr0 : iProp «Σ») ⊢ iprop(|==> ((k ↦src v') ∗ FMR))) ->
          msimi true pt (k_src PUnit.unit) i_tgt fmr0) :
      _msim' msimc RR msimi ps pt
        (msim_sput_src k v' k_src) i_tgt fmr
  | msim_sput_tgt_uninit
      (MSIM_SPUT_TGT_UNINIT : True)
      (ps pt : Bool) (fmr : GRAUR «Σ») (FMR : iProp «Σ»)
      (i_src : itree (crisE.{g} «Σ») Rs)
      (k_tgt : EventUnit.{g} -> itree (crisE.{g} «Σ») Rt)
      (k : key) (v' : Any.t.{g})
      (CUR : (Own fmr : iProp «Σ») ⊢ iprop(|==> (uninit_tgt k ∗ FMR)))
      (K : ∀ fmr0,
        ✓ fmr0 ->
        ((Own fmr0 : iProp «Σ») ⊢ iprop(|==> ((k ↦tgt v') ∗ FMR))) ->
          msimi ps true i_src (k_tgt PUnit.unit) fmr0) :
      _msim' msimc RR msimi ps pt
        i_src (msim_sput_tgt k v' k_tgt) fmr
  | msim_sget_src_uninit
      (MSIM_SGET_SRC_UNINIT : True)
      (ps pt : Bool) (fmr : GRAUR «Σ») (FMR : iProp «Σ»)
      (k_src : Any.t.{g} -> itree (crisE.{g} «Σ») Rs)
      (i_tgt : itree (crisE.{g} «Σ») Rt)
      (k : key)
      (CUR : (Own fmr : iProp «Σ») ⊢ iprop(|==> (uninit_src k ∗ FMR)))
      (K : ∀ fmr0,
        ✓ fmr0 ->
        ((Own fmr0 : iProp «Σ») ⊢ iprop(|==> (uninit_src k ∗ FMR))) ->
          msimi true pt
            (k_src (Any.upcast (T := ULift.{g,0} Unit) (ULift.up ())))
            i_tgt fmr0) :
      _msim' msimc RR msimi ps pt
        (msim_sget_src k k_src) i_tgt fmr
  | msim_sget_tgt_uninit
      (MSIM_SGET_TGT_UNINIT : True)
      (ps pt : Bool) (fmr : GRAUR «Σ») (FMR : iProp «Σ»)
      (i_src : itree (crisE.{g} «Σ») Rs)
      (k_tgt : Any.t.{g} -> itree (crisE.{g} «Σ») Rt)
      (k : key)
      (CUR : (Own fmr : iProp «Σ») ⊢ iprop(|==> (uninit_tgt k ∗ FMR)))
      (K : ∀ fmr0,
        ✓ fmr0 ->
        ((Own fmr0 : iProp «Σ») ⊢ iprop(|==> (uninit_tgt k ∗ FMR))) ->
          msimi ps true i_src
            (k_tgt (Any.upcast (T := ULift.{g,0} Unit) (ULift.up ())))
            fmr0) :
      _msim' msimc RR msimi ps pt
        i_src (msim_sget_tgt k k_tgt) fmr
  | msim_assume_src
      (MSIM_ASSUME_SRC : True)
      (ps pt : Bool) (fmr : GRAUR «Σ»)
      (iP : iProp «Σ»)
      (k_src : EventUnit.{g} -> itree (crisE.{g} «Σ») Rs)
      (i_tgt : itree (crisE.{g} «Σ») Rt)
      (FMR : iProp «Σ»)
      (CUR : (Own fmr : iProp «Σ») ⊢ iprop(|==> FMR))
      (K : ∀ fmr0,
        ✓ fmr0 ->
        ((Own fmr0 : iProp «Σ») ⊢ iprop(|==> (iP ∗ FMR))) ->
          msimi true pt (k_src PUnit.unit) i_tgt fmr0) :
      _msim' msimc RR msimi ps pt
        (msim_assume_src iP k_src) i_tgt fmr
  | msim_assume_tgt
      (MSIM_ASSUME_TGT : True)
      (ps pt : Bool) (fmr : GRAUR «Σ»)
      (iP : iProp «Σ»)
      (i_src : itree (crisE.{g} «Σ») Rs)
      (k_tgt : EventUnit.{g} -> itree (crisE.{g} «Σ») Rt)
      (FMR : iProp «Σ»)
      (CUR : (Own fmr : iProp «Σ») ⊢ iprop(|==> (iP ∗ FMR)))
      (K : ∀ fmr0,
        ✓ fmr0 ->
        ((Own fmr0 : iProp «Σ») ⊢ iprop(|==> FMR)) ->
          msimi ps true i_src (k_tgt PUnit.unit) fmr0) :
      _msim' msimc RR msimi ps pt
        i_src (msim_assume_tgt iP k_tgt) fmr
  | msim_assume_res_src
      (MSIM_ASSUME_RES_SRC : True)
      (ps pt : Bool) (fmr : GRAUR «Σ»)
      (r : GRAUR «Σ»)
      (k_src : EventUnit.{g} -> itree (crisE.{g} «Σ») Rs)
      (i_tgt : itree (crisE.{g} «Σ») Rt)
      (FMR : iProp «Σ»)
      (CUR : (Own fmr : iProp «Σ») ⊢ iprop(|==> FMR))
      (K : ∀ fmr0,
        ✓ fmr0 ->
        ((Own fmr0 : iProp «Σ») ⊢ iprop(|==> (Own r ∗ FMR))) ->
          msimi true pt (k_src PUnit.unit) i_tgt fmr0) :
      _msim' msimc RR msimi ps pt
        (msim_assume_res_src r k_src) i_tgt fmr
  | msim_assume_res_tgt
      (MSIM_ASSUME_PRECISE_TGT : True)
      (ps pt : Bool) (fmr : GRAUR «Σ»)
      (r : GRAUR «Σ»)
      (i_src : itree (crisE.{g} «Σ») Rs)
      (k_tgt : EventUnit.{g} -> itree (crisE.{g} «Σ») Rt)
      (FMR : iProp «Σ»)
      (CUR : (Own fmr : iProp «Σ») ⊢ iprop(|==> (Own r ∗ FMR)))
      (K : ∀ fmr0,
        ✓ fmr0 ->
        ((Own fmr0 : iProp «Σ») ⊢ iprop(|==> FMR)) ->
          msimi ps true i_src (k_tgt PUnit.unit) fmr0) :
      _msim' msimc RR msimi ps pt
        i_src (msim_assume_res_tgt r k_tgt) fmr
  | msim_guarantee_src
      (MSIM_GUARANTEE_SRC : True)
      (ps pt : Bool) (fmr : GRAUR «Σ»)
      (iP : iProp «Σ»)
      (k_src : EventUnit.{g} -> itree (crisE.{g} «Σ») Rs)
      (i_tgt : itree (crisE.{g} «Σ») Rt)
      (FMR : iProp «Σ»)
      (CUR : (Own fmr : iProp «Σ») ⊢ iprop(|==> (iP ∗ FMR)))
      (K : ∀ fmr0,
        ✓ fmr0 ->
        ((Own fmr0 : iProp «Σ») ⊢ iprop(|==> FMR)) ->
          msimi true pt (k_src PUnit.unit) i_tgt fmr0) :
      _msim' msimc RR msimi ps pt
        (msim_guarantee_src iP k_src) i_tgt fmr
  | msim_guarantee_tgt
      (MSIM_GUARANTEE_TGT : True)
      (ps pt : Bool) (fmr : GRAUR «Σ»)
      (iP : iProp «Σ»)
      (i_src : itree (crisE.{g} «Σ») Rs)
      (k_tgt : EventUnit.{g} -> itree (crisE.{g} «Σ») Rt)
      (FMR : iProp «Σ»)
      (CUR : (Own fmr : iProp «Σ») ⊢ iprop(|==> FMR))
      (K : ∀ fmr0,
        ✓ fmr0 ->
        ((Own fmr0 : iProp «Σ») ⊢ iprop(|==> (iP ∗ FMR))) ->
          msimi ps true i_src (k_tgt PUnit.unit) fmr0) :
      _msim' msimc RR msimi ps pt
        i_src (msim_guarantee_tgt iP k_tgt) fmr
  | msim_spawn
      (MSIM_SPAWN : True)
      (ps pt : Bool) (fmr : GRAUR «Σ»)
      (fn : String) (arg : Any.t.{g})
      (k_src : EventNat.{g} -> itree (crisE.{g} «Σ») Rs)
      (k_tgt : EventNat.{g} -> itree (crisE.{g} «Σ») Rt)
      (K : ∀ tid, msimi true true (k_src tid) (k_tgt tid) fmr) :
      _msim' msimc RR msimi ps pt
        (msim_spawn_src (fn := fn) (varg := arg) k_src)
        (msim_spawn_tgt (fn := fn) (varg := arg) k_tgt) fmr
  | msim_yield
      (MSIM_YIELD : True)
      (ps pt : Bool) (fmr : GRAUR «Σ»)
      (tid : Nat)
      (k_src : EventUnit.{g} -> itree (crisE.{g} «Σ») Rs)
      (k_tgt : EventUnit.{g} -> itree (crisE.{g} «Σ») Rt)
      (FR : iProp «Σ»)
      (INV : (Own fmr : iProp «Σ») ⊢ iprop(|==> (Ist ∗ FR)))
      (K : ∀ fmr0,
        ✓ fmr0 ->
        ((Own fmr0 : iProp «Σ») ⊢ iprop(|==> (Ist ∗ FR))) ->
          msimi true true (k_src PUnit.unit) (k_tgt PUnit.unit) fmr0) :
      _msim' msimc RR msimi ps pt
        (msim_yield_src (tid := tid) k_src)
        (msim_yield_tgt (tid := tid) k_tgt) fmr
  | msim_gettid
      (MSIM_GETTID : True)
      (ps pt : Bool) (fmr : GRAUR «Σ»)
      (k_src : EventNat.{g} -> itree (crisE.{g} «Σ») Rs)
      (k_tgt : EventNat.{g} -> itree (crisE.{g} «Σ») Rt)
      (K : ∀ tid, msimi true true (k_src tid) (k_tgt tid) fmr) :
      _msim' msimc RR msimi ps pt
        (msim_gettid_src k_src) (msim_gettid_tgt k_tgt) fmr
  | msim_call_none
      (MSIM_CALL_NONE : True)
      (ps pt : Bool) (fmr : GRAUR «Σ»)
      (fn : String) (varg : Any.t.{g})
      (k_src : Any.t.{g} -> itree (crisE.{g} «Σ») Rs)
      (i_tgt : itree (crisE.{g} «Σ») Rt)
      (CLOSED : ctx = contextuality.closed)
      (FUN : (PartialMap.get? fl_src (fname.funid fn)).join = none) :
      _msim' msimc RR msimi ps pt
        (msim_call_src (fn := fn) (varg := varg) k_src)
        i_tgt fmr
  | msim_spawn_none
      (MSIM_SPAWN_NONE : True)
      (ps pt : Bool) (fmr : GRAUR «Σ»)
      (fn : String) (varg : Any.t.{g})
      (k_src : EventNat.{g} -> itree (crisE.{g} «Σ») Rs)
      (i_tgt : itree (crisE.{g} «Σ») Rt)
      (CLOSED : ctx = contextuality.closed)
      (FUN : (PartialMap.get? fl_src (fname.funid fn)).join = none) :
      _msim' msimc RR msimi ps pt
        (msim_spawn_src (fn := fn) (varg := varg) k_src)
        i_tgt fmr
  | msim_progress
      (MSIM_PROGRESS : True)
      (i_src : itree (crisE.{g} «Σ») Rs)
      (i_tgt : itree (crisE.{g} «Σ») Rt)
      (fmr : GRAUR «Σ»)
      (SIM : msimc Rs Rt RR false false i_src i_tgt fmr) :
      _msim' msimc RR msimi true true i_src i_tgt fmr

@[rocq_alias _msim]
inductive _msim
    (msim : msim_rel.{g,rs,rt} «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt) :
    msim_type.{g,rs,rt} «Σ» Rs Rt where
  | msim_intro {ps pt : Bool}
      {i_src : itree (crisE.{g} «Σ») Rs}
      {i_tgt : itree (crisE.{g} «Σ») Rt}
      {fmr : GRAUR «Σ»}
      (fmr0 : ∀
        (NODFS : FinMap.map_Forall
          (fun _ (v : Option (fbody.{g} «Σ»)) =>
            v.isSome = true) fl_src)
        (NODFT : FinMap.map_Forall
          (fun _ (v : Option (fbody.{g} «Σ»)) =>
            v.isSome = true) fl_tgt),
        ✓ fmr -> GRAUR «Σ»)
      (IN : ∀ NODFS NODFT (WF : ✓ fmr),
          _msim' (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
            msim RR (_msim msim RR) ps pt i_src i_tgt
            (fmr0 NODFS NODFT WF))
      (UPD : ∀ NODFS NODFT (WF : ✓ fmr),
          ((Own fmr : iProp «Σ») ⊢ iprop(|==> Own (fmr0 NODFS NODFT WF)))) :
      _msim msim RR ps pt i_src i_tgt fmr

@[rocq_alias msim]
def msim {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt) :
    msim_type.{g,rs,rt} «Σ» Rs Rt :=
  paco8 (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)) Bot8
    Rs Rt RR

theorem _msim_intro_hsupd
    (r : msim_rel.{g,rs,rt} «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    {ps pt : Bool}
    {i_src : itree (crisE.{g} «Σ») Rs}
    {i_tgt : itree (crisE.{g} «Σ») Rt}
    {fmr : GRAUR «Σ»}
    (IN : ∀
      (NODFS : FinMap.map_Forall
        (fun _ (v : Option (fbody.{g} «Σ»)) =>
          v.isSome = true) fl_src)
      (NODFT : FinMap.map_Forall
        (fun _ (v : Option (fbody.{g} «Σ»)) =>
          v.isSome = true) fl_tgt),
      hsupd
        (_msim' (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
          r RR (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
            r RR) ps pt i_src i_tgt) fmr) :
    _msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
      r RR ps pt i_src i_tgt fmr := by
  classical
  refine _msim.msim_intro
    (fmr0 := fun NODFS NODFT WF =>
      Exists.choose (IN NODFS NODFT WF)) ?_ ?_
  · intro NODFS NODFT WF
    exact (Exists.choose_spec (IN NODFS NODFT WF)).1
  · intro NODFS NODFT WF
    exact (Exists.choose_spec (IN NODFS NODFT WF)).2

private theorem _msim_hsupd
    (r : msim_rel.{g,rs,rt} «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (ps pt : Bool)
    (i_src : itree (crisE.{g} «Σ») Rs)
    (i_tgt : itree (crisE.{g} «Σ») Rt)
    (fmr : GRAUR «Σ»)
    (SIM : _msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
      r RR ps pt i_src i_tgt fmr) :
    ∀
      (NODFS : FinMap.map_Forall
        (fun _ (v : Option (fbody.{g} «Σ»)) =>
          v.isSome = true) fl_src)
      (NODFT : FinMap.map_Forall
        (fun _ (v : Option (fbody.{g} «Σ»)) =>
          v.isSome = true) fl_tgt),
      hsupd
        (_msim' (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
          r RR (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
            (Ist := Ist) r RR) ps pt i_src i_tgt) fmr := by
  intro NODFS NODFT WF
  cases SIM with
  | msim_intro fmr0 IN UPD =>
      exact ⟨fmr0 NODFS NODFT WF, IN NODFS NODFT WF,
        UPD NODFS NODFT WF⟩

@[rocq_alias _msim'_mon]
theorem _msim'_mon
    (r r' : msim_rel.{g,rs,rt} «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (s s' : msim_type.{g,rs,rt} «Σ» Rs Rt)
    (LEr : r <8= r') (LEs : s <5= s') :
    _msim' (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
      r RR s <5=
    _msim' (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
      r' RR s' := by
  intro ps pt i_src i_tgt fmr h
  cases h with
  | msim_ret MSIM_RET ps pt fmr v_src v_tgt «RET» =>
      exact _msim'.msim_ret MSIM_RET ps pt fmr v_src v_tgt «RET»
  | msim_call MSIM_CALL ps pt fmr fn varg k_src k_tgt FR INV K =>
      apply _msim'.msim_call MSIM_CALL ps pt fmr fn varg k_src k_tgt FR INV
      intro vret fmr0 VALID INV0
      exact LEs true true (k_src vret) (k_tgt vret) fmr0
        (K vret fmr0 VALID INV0)
  | msim_io MSIM_IO ps pt fmr I O fn varg k_src k_tgt K =>
      apply _msim'.msim_io MSIM_IO ps pt fmr I O fn varg k_src k_tgt
      intro vret
      exact LEs true true (k_src vret) (k_tgt vret) fmr (K vret)
  | msim_inline_src MSIM_INLINE_SRC ps pt fmr fn f varg k_src i_tgt FUN K =>
      exact _msim'.msim_inline_src MSIM_INLINE_SRC ps pt fmr fn f varg
        k_src i_tgt FUN
        (LEs true pt (ret <- f varg ;; Tau (k_src ret)) i_tgt fmr K)
  | msim_inline_tgt MSIM_INLINE_TGT ps pt fmr fn f varg i_src k_tgt FUN K =>
      exact _msim'.msim_inline_tgt MSIM_INLINE_TGT ps pt fmr fn f varg
        i_src k_tgt FUN
        (LEs ps true i_src (ret <- f varg ;; Tau (k_tgt ret)) fmr K)
  | msim_tau_src MSIM_TAU_SRC ps pt fmr i_src i_tgt K =>
      exact _msim'.msim_tau_src MSIM_TAU_SRC ps pt fmr i_src i_tgt
        (LEs true pt i_src i_tgt fmr K)
  | msim_tau_tgt MSIM_TAU_TGT ps pt fmr i_src i_tgt K =>
      exact _msim'.msim_tau_tgt MSIM_TAU_TGT ps pt fmr i_src i_tgt
        (LEs ps true i_src i_tgt fmr K)
  | msim_choose_src MSIM_CHOOSE_SRC ps pt fmr X x k_src i_tgt K =>
      exact _msim'.msim_choose_src MSIM_CHOOSE_SRC ps pt fmr X x k_src i_tgt
        (LEs true pt (k_src x) i_tgt fmr K)
  | msim_choose_tgt MSIM_CHOOSE_TGT ps pt fmr X i_src k_tgt K =>
      apply _msim'.msim_choose_tgt MSIM_CHOOSE_TGT ps pt fmr X i_src k_tgt
      intro x
      exact LEs ps true i_src (k_tgt x) fmr (K x)
  | msim_take_src MSIM_TAKE_SRC ps pt fmr X k_src i_tgt K =>
      apply _msim'.msim_take_src MSIM_TAKE_SRC ps pt fmr X k_src i_tgt
      intro x
      exact LEs true pt (k_src x) i_tgt fmr (K x)
  | msim_take_tgt MSIM_TAKE_TGT ps pt fmr X x i_src k_tgt K =>
      exact _msim'.msim_take_tgt MSIM_TAKE_TGT ps pt fmr X x i_src k_tgt
        (LEs ps true i_src (k_tgt x) fmr K)
  | msim_sput_src MSIM_SPUT_SRC ps pt fmr FMR k_src i_tgt k v v' CUR K =>
      apply _msim'.msim_sput_src MSIM_SPUT_SRC ps pt fmr FMR k_src i_tgt
        k v v' CUR
      intro fmr0 VALID NEW
      exact LEs true pt (k_src PUnit.unit) i_tgt fmr0 (K fmr0 VALID NEW)
  | msim_sput_tgt MSIM_SPUT_TGT ps pt fmr FMR i_src k_tgt k v v' CUR K =>
      apply _msim'.msim_sput_tgt MSIM_SPUT_TGT ps pt fmr FMR i_src k_tgt
        k v v' CUR
      intro fmr0 VALID NEW
      exact LEs ps true i_src (k_tgt PUnit.unit) fmr0 (K fmr0 VALID NEW)
  | msim_sget_src MSIM_SGET_SRC ps pt fmr FMR k_src i_tgt k v CUR K =>
      apply _msim'.msim_sget_src MSIM_SGET_SRC ps pt fmr FMR k_src i_tgt
        k v CUR
      intro fmr0 VALID NEW
      exact LEs true pt (k_src v) i_tgt fmr0 (K fmr0 VALID NEW)
  | msim_sget_tgt MSIM_SGET_TGT ps pt fmr FMR i_src k_tgt k v CUR K =>
      apply _msim'.msim_sget_tgt MSIM_SGET_TGT ps pt fmr FMR i_src k_tgt
        k v CUR
      intro fmr0 VALID NEW
      exact LEs ps true i_src (k_tgt v) fmr0 (K fmr0 VALID NEW)
  | msim_sput_src_uninit MSIM_SPUT_SRC_UNINIT ps pt fmr FMR k_src i_tgt k v' CUR K =>
      apply _msim'.msim_sput_src_uninit MSIM_SPUT_SRC_UNINIT ps pt fmr FMR
        k_src i_tgt k v' CUR
      intro fmr0 VALID NEW
      exact LEs true pt (k_src PUnit.unit) i_tgt fmr0 (K fmr0 VALID NEW)
  | msim_sput_tgt_uninit MSIM_SPUT_TGT_UNINIT ps pt fmr FMR i_src k_tgt k v' CUR K =>
      apply _msim'.msim_sput_tgt_uninit MSIM_SPUT_TGT_UNINIT ps pt fmr FMR
        i_src k_tgt k v' CUR
      intro fmr0 VALID NEW
      exact LEs ps true i_src (k_tgt PUnit.unit) fmr0 (K fmr0 VALID NEW)
  | msim_sget_src_uninit MSIM_SGET_SRC_UNINIT ps pt fmr FMR k_src i_tgt k CUR K =>
      apply _msim'.msim_sget_src_uninit MSIM_SGET_SRC_UNINIT ps pt fmr FMR
        k_src i_tgt k CUR
      intro fmr0 VALID NEW
      exact LEs true pt
        (k_src (Any.upcast (T := ULift.{g,0} Unit) (ULift.up ())))
        i_tgt fmr0 (K fmr0 VALID NEW)
  | msim_sget_tgt_uninit MSIM_SGET_TGT_UNINIT ps pt fmr FMR i_src k_tgt k CUR K =>
      apply _msim'.msim_sget_tgt_uninit MSIM_SGET_TGT_UNINIT ps pt fmr FMR
        i_src k_tgt k CUR
      intro fmr0 VALID NEW
      exact LEs ps true i_src
        (k_tgt (Any.upcast (T := ULift.{g,0} Unit) (ULift.up ())))
        fmr0 (K fmr0 VALID NEW)
  | msim_assume_src MSIM_ASSUME_SRC ps pt fmr iP k_src i_tgt FMR CUR K =>
      apply _msim'.msim_assume_src MSIM_ASSUME_SRC ps pt fmr iP k_src i_tgt FMR CUR
      intro fmr0 VALID NEW
      exact LEs true pt (k_src PUnit.unit) i_tgt fmr0 (K fmr0 VALID NEW)
  | msim_assume_tgt MSIM_ASSUME_TGT ps pt fmr iP i_src k_tgt FMR CUR K =>
      apply _msim'.msim_assume_tgt MSIM_ASSUME_TGT ps pt fmr iP i_src k_tgt FMR CUR
      intro fmr0 VALID NEW
      exact LEs ps true i_src (k_tgt PUnit.unit) fmr0 (K fmr0 VALID NEW)
  | msim_assume_res_src MSIM_ASSUME_RES_SRC ps pt fmr r0 k_src i_tgt FMR CUR K =>
      apply _msim'.msim_assume_res_src MSIM_ASSUME_RES_SRC ps pt fmr r0
        k_src i_tgt FMR CUR
      intro fmr0 VALID NEW
      exact LEs true pt (k_src PUnit.unit) i_tgt fmr0 (K fmr0 VALID NEW)
  | msim_assume_res_tgt MSIM_ASSUME_PRECISE_TGT ps pt fmr r0 i_src k_tgt FMR CUR K =>
      apply _msim'.msim_assume_res_tgt MSIM_ASSUME_PRECISE_TGT ps pt fmr r0
        i_src k_tgt FMR CUR
      intro fmr0 VALID NEW
      exact LEs ps true i_src (k_tgt PUnit.unit) fmr0 (K fmr0 VALID NEW)
  | msim_guarantee_src MSIM_GUARANTEE_SRC ps pt fmr iP k_src i_tgt FMR CUR K =>
      apply _msim'.msim_guarantee_src MSIM_GUARANTEE_SRC ps pt fmr iP k_src
        i_tgt FMR CUR
      intro fmr0 VALID NEW
      exact LEs true pt (k_src PUnit.unit) i_tgt fmr0 (K fmr0 VALID NEW)
  | msim_guarantee_tgt MSIM_GUARANTEE_TGT ps pt fmr iP i_src k_tgt FMR CUR K =>
      apply _msim'.msim_guarantee_tgt MSIM_GUARANTEE_TGT ps pt fmr iP i_src
        k_tgt FMR CUR
      intro fmr0 VALID NEW
      exact LEs ps true i_src (k_tgt PUnit.unit) fmr0 (K fmr0 VALID NEW)
  | msim_spawn MSIM_SPAWN ps pt fmr fn arg k_src k_tgt K =>
      apply _msim'.msim_spawn MSIM_SPAWN ps pt fmr fn arg k_src k_tgt
      intro tid
      exact LEs true true (k_src tid) (k_tgt tid) fmr (K tid)
  | msim_yield MSIM_YIELD ps pt fmr tid k_src k_tgt FR INV K =>
      apply _msim'.msim_yield MSIM_YIELD ps pt fmr tid k_src k_tgt FR INV
      intro fmr0 VALID INV0
      exact LEs true true (k_src PUnit.unit) (k_tgt PUnit.unit) fmr0
        (K fmr0 VALID INV0)
  | msim_gettid MSIM_GETTID ps pt fmr k_src k_tgt K =>
      apply _msim'.msim_gettid MSIM_GETTID ps pt fmr k_src k_tgt
      intro tid
      exact LEs true true (k_src tid) (k_tgt tid) fmr (K tid)
  | msim_call_none MSIM_CALL_NONE ps pt fmr fn varg k_src i_tgt CLOSED FUN =>
      exact _msim'.msim_call_none MSIM_CALL_NONE ps pt fmr fn varg k_src i_tgt
        CLOSED FUN
  | msim_spawn_none MSIM_SPAWN_NONE ps pt fmr fn varg k_src i_tgt CLOSED FUN =>
      exact _msim'.msim_spawn_none MSIM_SPAWN_NONE ps pt fmr fn varg k_src i_tgt
        CLOSED FUN
  | msim_progress MSIM_PROGRESS i_src i_tgt fmr SIM =>
      exact _msim'.msim_progress MSIM_PROGRESS i_src i_tgt fmr
        (LEr Rs Rt RR false false i_src i_tgt fmr SIM)

@[rocq_alias _msim_tarski]
theorem _msim_tarski
    (r : msim_rel.{g,rs,rt} «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (P : msim_type.{g,rs,rt} «Σ» Rs Rt)
    (FIX : ∀ ps pt i_src i_tgt fmr,
      (∀
        (NODFS : FinMap.map_Forall
          (fun _ (v : Option (fbody.{g} «Σ»)) =>
            v.isSome = true) fl_src)
        (NODFT : FinMap.map_Forall
          (fun _ (v : Option (fbody.{g} «Σ»)) =>
            v.isSome = true) fl_tgt),
        hsupd
          (_msim' (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
            r RR P ps pt i_src i_tgt) fmr) ->
      P ps pt i_src i_tgt fmr) :
    _msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist) r RR <5= P := by
  intro ps pt i_src i_tgt fmr h
  refine _msim.rec
    (motive_1 := fun ps pt i_src i_tgt fmr _ => P ps pt i_src i_tgt fmr)
    (motive_2 := fun ps pt i_src i_tgt fmr _ =>
      _msim' (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
        r RR P ps pt i_src i_tgt fmr)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    h
  · intro ps pt i_src i_tgt fmr fmr0 IN UPD IH
    apply FIX
    intro NODFS NODFT WF
    exact ⟨fmr0 NODFS NODFT WF, IH NODFS NODFT WF,
      UPD NODFS NODFT WF⟩
  · intros; apply _msim'.msim_ret <;> assumption
  · intros; apply _msim'.msim_call <;> assumption
  · intros; apply _msim'.msim_io <;> assumption
  · intros; apply _msim'.msim_inline_src <;> assumption
  · intros; apply _msim'.msim_inline_tgt <;> assumption
  · intros; apply _msim'.msim_tau_src <;> assumption
  · intros; apply _msim'.msim_tau_tgt <;> assumption
  · intros; apply _msim'.msim_choose_src <;> assumption
  · intros; apply _msim'.msim_choose_tgt <;> assumption
  · intros; apply _msim'.msim_take_src <;> assumption
  · intros; apply _msim'.msim_take_tgt <;> assumption
  · intros; apply _msim'.msim_sput_src <;> assumption
  · intros; apply _msim'.msim_sput_tgt <;> assumption
  · intros; apply _msim'.msim_sget_src <;> assumption
  · intros; apply _msim'.msim_sget_tgt <;> assumption
  · intros; apply _msim'.msim_sput_src_uninit <;> assumption
  · intros; apply _msim'.msim_sput_tgt_uninit <;> assumption
  · intros; apply _msim'.msim_sget_src_uninit <;> assumption
  · intros; apply _msim'.msim_sget_tgt_uninit <;> assumption
  · intros; apply _msim'.msim_assume_src <;> assumption
  · intros; apply _msim'.msim_assume_tgt <;> assumption
  · intros; apply _msim'.msim_assume_res_src <;> assumption
  · intros; apply _msim'.msim_assume_res_tgt <;> assumption
  · intros; apply _msim'.msim_guarantee_src <;> assumption
  · intros; apply _msim'.msim_guarantee_tgt <;> assumption
  · intros; apply _msim'.msim_spawn <;> assumption
  · intros; apply _msim'.msim_yield <;> assumption
  · intros; apply _msim'.msim_gettid <;> assumption
  · intros; apply _msim'.msim_call_none <;> assumption
  · intros; apply _msim'.msim_spawn_none <;> assumption
  · intros; apply _msim'.msim_progress <;> assumption

@[rocq_alias _msim_mon, paco]
theorem _msim_mon :
    Monotone8 (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)) := by
  intro Rs Rt RR ps pt sti_src sti_tgt fmr r r' h le
  refine _msim_tarski (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
    r RR
    (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist) r' RR)
    ?_ ps pt sti_src sti_tgt fmr h
  intro ps pt sti_src sti_tgt fmr IN
  classical
  refine _msim.msim_intro
    (fmr0 := fun NODFS NODFT WF =>
      Exists.choose (IN NODFS NODFT WF)) ?_ ?_
  · intro NODFS NODFT WF
    exact (_msim'_mon (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
      r r' RR
      (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist) r' RR)
      (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist) r' RR)
      le (fun _ _ _ _ _ h => h)
      ps pt sti_src sti_tgt
      (Exists.choose (IN NODFS NODFT WF))
      (Exists.choose_spec (IN NODFS NODFT WF)).1)
  · intro NODFS NODFT WF
    exact (Exists.choose_spec (IN NODFS NODFT WF)).2

@[rocq_alias _msim_mon_auto]
theorem _msim_mon_auto
    (r r' : msim_rel.{g,rs,rt} «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (ps pt : Bool)
    (sti_src : itree (crisE.{g} «Σ») Rs)
    (sti_tgt : itree (crisE.{g} «Σ») Rt)
    (fmr : GRAUR «Σ»)
    (REL : _msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
      r RR ps pt sti_src sti_tgt fmr)
    (LEr : r <8= r') :
    _msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
      r' RR ps pt sti_src sti_tgt fmr :=
  _msim_mon (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
    Rs Rt RR ps pt sti_src sti_tgt fmr r r' REL LEr

@[rocq_alias _msim_tarski_strong]
theorem _msim_tarski_strong
    (r : msim_rel.{g,rs,rt} «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (P : msim_type.{g,rs,rt} «Σ» Rs Rt)
    (FIX : ∀ ps pt sti_src sti_tgt fmr,
      (∀
        (NODFS : FinMap.map_Forall
          (fun _ (v : Option (fbody.{g} «Σ»)) =>
            v.isSome = true) fl_src)
        (NODFT : FinMap.map_Forall
          (fun _ (v : Option (fbody.{g} «Σ»)) =>
            v.isSome = true) fl_tgt),
        hsupd
          (_msim' (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
            r RR
            ((P ∩₅ _msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
              (Ist := Ist) r RR))
            ps pt sti_src sti_tgt) fmr) ->
      P ps pt sti_src sti_tgt fmr) :
    _msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist) r RR <5= P := by
  have H :
      _msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist) r RR <5=
        (P ∩₅ _msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist) r RR) := by
    refine _msim_tarski (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) r RR
      (P ∩₅ _msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) r RR) ?_
    intro ps pt sti_src sti_tgt fmr IN
    constructor
    · exact FIX ps pt sti_src sti_tgt fmr IN
    · apply _msim_intro_hsupd (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) r RR
      intro NODFS NODFT
      exact hsupd_mon _ _ _ (IN NODFS NODFT) (by
        intro fmr0 hrel
        exact _msim'_mon (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) r r RR
          (P ∩₅ _msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
            (Ist := Ist) r RR)
          (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
            (Ist := Ist) r RR)
          (fun _ _ _ _ _ _ _ _ h => h)
          (fun _ _ _ _ _ h => h.2)
          ps pt sti_src sti_tgt fmr0 hrel)
  intro ps pt sti_src sti_tgt fmr h
  exact (H ps pt sti_src sti_tgt fmr h).1

private theorem _msim'_flag_mon
    (r : msim_rel.{g,rs,rt} «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (P : msim_type.{g,rs,rt} «Σ» Rs Rt)
    {ps pt ps' pt' : Bool}
    {st_src : itree (crisE.{g} «Σ») Rs}
    {st_tgt : itree (crisE.{g} «Σ») Rt}
    {fmr : GRAUR «Σ»}
    (SIM : _msim' (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
      r RR P ps pt st_src st_tgt fmr)
    (IH : ∀ ps pt st_src st_tgt fmr,
      P ps pt st_src st_tgt fmr ->
      ∀ ps' pt', (ps = true -> ps' = true) -> (pt = true -> pt' = true) ->
        _msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
          r RR ps' pt' st_src st_tgt fmr)
    (SRC : ps = true -> ps' = true)
    (TGT : pt = true -> pt' = true) :
    _msim' (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
      r RR (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
        r RR) ps' pt' st_src st_tgt fmr := by
  cases SIM with
  | msim_ret MSIM_RET ps pt fmr v_src v_tgt «RET» =>
      exact _msim'.msim_ret MSIM_RET ps' pt' fmr v_src v_tgt «RET»
  | msim_call MSIM_CALL ps pt fmr fn varg k_src k_tgt FR INV K =>
      apply _msim'.msim_call MSIM_CALL ps' pt' fmr fn varg k_src k_tgt FR INV
      intro vret fmr0 VALID INV0
      exact IH true true (k_src vret) (k_tgt vret) fmr0
        (K vret fmr0 VALID INV0) true true (by intro _; rfl)
        (by intro _; rfl)
  | msim_io MSIM_IO ps pt fmr I O fn varg k_src k_tgt K =>
      apply _msim'.msim_io MSIM_IO ps' pt' fmr I O fn varg k_src k_tgt
      intro vret
      exact IH true true (k_src vret) (k_tgt vret) fmr (K vret)
        true true (by intro _; rfl) (by intro _; rfl)
  | msim_inline_src MSIM_INLINE_SRC ps pt fmr fn f varg k_src i_tgt FUN K =>
      exact _msim'.msim_inline_src MSIM_INLINE_SRC ps' pt' fmr fn f varg
        k_src st_tgt FUN
        (IH true pt (ret <- f varg ;; Tau (k_src ret)) st_tgt fmr K
          true pt' (by intro _; rfl) TGT)
  | msim_inline_tgt MSIM_INLINE_TGT ps pt fmr fn f varg i_src k_tgt FUN K =>
      exact _msim'.msim_inline_tgt MSIM_INLINE_TGT ps' pt' fmr fn f varg
        st_src k_tgt FUN
        (IH ps true st_src (ret <- f varg ;; Tau (k_tgt ret)) fmr K
          ps' true SRC (by intro _; rfl))
  | msim_tau_src MSIM_TAU_SRC ps pt fmr i_src i_tgt K =>
      exact _msim'.msim_tau_src MSIM_TAU_SRC ps' pt' fmr i_src st_tgt
        (IH true pt i_src st_tgt fmr K true pt' (by intro _; rfl) TGT)
  | msim_tau_tgt MSIM_TAU_TGT ps pt fmr i_src i_tgt K =>
      exact _msim'.msim_tau_tgt MSIM_TAU_TGT ps' pt' fmr st_src i_tgt
        (IH ps true st_src i_tgt fmr K ps' true SRC (by intro _; rfl))
  | msim_choose_src MSIM_CHOOSE_SRC ps pt fmr X x k_src i_tgt K =>
      exact _msim'.msim_choose_src MSIM_CHOOSE_SRC ps' pt' fmr X x k_src st_tgt
        (IH true pt (k_src x) st_tgt fmr K true pt' (by intro _; rfl) TGT)
  | msim_choose_tgt MSIM_CHOOSE_TGT ps pt fmr X i_src k_tgt K =>
      apply _msim'.msim_choose_tgt MSIM_CHOOSE_TGT ps' pt' fmr X st_src k_tgt
      intro x
      exact IH ps true st_src (k_tgt x) fmr (K x) ps' true SRC
        (by intro _; rfl)
  | msim_take_src MSIM_TAKE_SRC ps pt fmr X k_src i_tgt K =>
      apply _msim'.msim_take_src MSIM_TAKE_SRC ps' pt' fmr X k_src st_tgt
      intro x
      exact IH true pt (k_src x) st_tgt fmr (K x) true pt'
        (by intro _; rfl) TGT
  | msim_take_tgt MSIM_TAKE_TGT ps pt fmr X x i_src k_tgt K =>
      exact _msim'.msim_take_tgt MSIM_TAKE_TGT ps' pt' fmr X x st_src k_tgt
        (IH ps true st_src (k_tgt x) fmr K ps' true SRC (by intro _; rfl))
  | msim_sput_src MSIM_SPUT_SRC ps pt fmr FMR k_src i_tgt k v v' CUR K =>
      apply _msim'.msim_sput_src MSIM_SPUT_SRC ps' pt' fmr FMR k_src st_tgt
        k v v' CUR
      intro fmr0 VALID NEW
      exact IH true pt (k_src PUnit.unit) st_tgt fmr0 (K fmr0 VALID NEW)
        true pt' (by intro _; rfl) TGT
  | msim_sput_tgt MSIM_SPUT_TGT ps pt fmr FMR i_src k_tgt k v v' CUR K =>
      apply _msim'.msim_sput_tgt MSIM_SPUT_TGT ps' pt' fmr FMR st_src k_tgt
        k v v' CUR
      intro fmr0 VALID NEW
      exact IH ps true st_src (k_tgt PUnit.unit) fmr0 (K fmr0 VALID NEW)
        ps' true SRC (by intro _; rfl)
  | msim_sget_src MSIM_SGET_SRC ps pt fmr FMR k_src i_tgt k v CUR K =>
      apply _msim'.msim_sget_src MSIM_SGET_SRC ps' pt' fmr FMR k_src st_tgt
        k v CUR
      intro fmr0 VALID NEW
      exact IH true pt (k_src v) st_tgt fmr0 (K fmr0 VALID NEW)
        true pt' (by intro _; rfl) TGT
  | msim_sget_tgt MSIM_SGET_TGT ps pt fmr FMR i_src k_tgt k v CUR K =>
      apply _msim'.msim_sget_tgt MSIM_SGET_TGT ps' pt' fmr FMR st_src k_tgt
        k v CUR
      intro fmr0 VALID NEW
      exact IH ps true st_src (k_tgt v) fmr0 (K fmr0 VALID NEW)
        ps' true SRC (by intro _; rfl)
  | msim_sput_src_uninit MSIM_SPUT_SRC_UNINIT ps pt fmr FMR k_src i_tgt k v' CUR K =>
      apply _msim'.msim_sput_src_uninit MSIM_SPUT_SRC_UNINIT ps' pt' fmr FMR
        k_src st_tgt k v' CUR
      intro fmr0 VALID NEW
      exact IH true pt (k_src PUnit.unit) st_tgt fmr0 (K fmr0 VALID NEW)
        true pt' (by intro _; rfl) TGT
  | msim_sput_tgt_uninit MSIM_SPUT_TGT_UNINIT ps pt fmr FMR i_src k_tgt k v' CUR K =>
      apply _msim'.msim_sput_tgt_uninit MSIM_SPUT_TGT_UNINIT ps' pt' fmr FMR
        st_src k_tgt k v' CUR
      intro fmr0 VALID NEW
      exact IH ps true st_src (k_tgt PUnit.unit) fmr0 (K fmr0 VALID NEW)
        ps' true SRC (by intro _; rfl)
  | msim_sget_src_uninit MSIM_SGET_SRC_UNINIT ps pt fmr FMR k_src i_tgt k CUR K =>
      apply _msim'.msim_sget_src_uninit MSIM_SGET_SRC_UNINIT ps' pt' fmr FMR
        k_src st_tgt k CUR
      intro fmr0 VALID NEW
      exact IH true pt
        (k_src (Any.upcast (T := ULift.{g,0} Unit) (ULift.up ())))
        st_tgt fmr0 (K fmr0 VALID NEW) true pt' (by intro _; rfl) TGT
  | msim_sget_tgt_uninit MSIM_SGET_TGT_UNINIT ps pt fmr FMR i_src k_tgt k CUR K =>
      apply _msim'.msim_sget_tgt_uninit MSIM_SGET_TGT_UNINIT ps' pt' fmr FMR
        st_src k_tgt k CUR
      intro fmr0 VALID NEW
      exact IH ps true st_src
        (k_tgt (Any.upcast (T := ULift.{g,0} Unit) (ULift.up ())))
        fmr0 (K fmr0 VALID NEW) ps' true SRC (by intro _; rfl)
  | msim_assume_src MSIM_ASSUME_SRC ps pt fmr iP k_src i_tgt FMR CUR K =>
      apply _msim'.msim_assume_src MSIM_ASSUME_SRC ps' pt' fmr iP k_src
        st_tgt FMR CUR
      intro fmr0 VALID NEW
      exact IH true pt (k_src PUnit.unit) st_tgt fmr0 (K fmr0 VALID NEW)
        true pt' (by intro _; rfl) TGT
  | msim_assume_tgt MSIM_ASSUME_TGT ps pt fmr iP i_src k_tgt FMR CUR K =>
      apply _msim'.msim_assume_tgt MSIM_ASSUME_TGT ps' pt' fmr iP st_src
        k_tgt FMR CUR
      intro fmr0 VALID NEW
      exact IH ps true st_src (k_tgt PUnit.unit) fmr0 (K fmr0 VALID NEW)
        ps' true SRC (by intro _; rfl)
  | msim_assume_res_src MSIM_ASSUME_RES_SRC ps pt fmr r0 k_src i_tgt FMR CUR K =>
      apply _msim'.msim_assume_res_src MSIM_ASSUME_RES_SRC ps' pt' fmr
        r0 k_src st_tgt FMR CUR
      intro fmr0 VALID NEW
      exact IH true pt (k_src PUnit.unit) st_tgt fmr0 (K fmr0 VALID NEW)
        true pt' (by intro _; rfl) TGT
  | msim_assume_res_tgt MSIM_ASSUME_PRECISE_TGT ps pt fmr r0 i_src k_tgt FMR CUR K =>
      apply _msim'.msim_assume_res_tgt MSIM_ASSUME_PRECISE_TGT ps' pt' fmr
        r0 st_src k_tgt FMR CUR
      intro fmr0 VALID NEW
      exact IH ps true st_src (k_tgt PUnit.unit) fmr0 (K fmr0 VALID NEW)
        ps' true SRC (by intro _; rfl)
  | msim_guarantee_src MSIM_GUARANTEE_SRC ps pt fmr iP k_src i_tgt FMR CUR K =>
      apply _msim'.msim_guarantee_src MSIM_GUARANTEE_SRC ps' pt' fmr iP
        k_src st_tgt FMR CUR
      intro fmr0 VALID NEW
      exact IH true pt (k_src PUnit.unit) st_tgt fmr0 (K fmr0 VALID NEW)
        true pt' (by intro _; rfl) TGT
  | msim_guarantee_tgt MSIM_GUARANTEE_TGT ps pt fmr iP i_src k_tgt FMR CUR K =>
      apply _msim'.msim_guarantee_tgt MSIM_GUARANTEE_TGT ps' pt' fmr iP
        st_src k_tgt FMR CUR
      intro fmr0 VALID NEW
      exact IH ps true st_src (k_tgt PUnit.unit) fmr0 (K fmr0 VALID NEW)
        ps' true SRC (by intro _; rfl)
  | msim_spawn MSIM_SPAWN ps pt fmr fn arg k_src k_tgt K =>
      apply _msim'.msim_spawn MSIM_SPAWN ps' pt' fmr fn arg k_src k_tgt
      intro tid
      exact IH true true (k_src tid) (k_tgt tid) fmr (K tid)
        true true (by intro _; rfl) (by intro _; rfl)
  | msim_yield MSIM_YIELD ps pt fmr tid k_src k_tgt FR INV K =>
      apply _msim'.msim_yield MSIM_YIELD ps' pt' fmr tid k_src k_tgt FR INV
      intro fmr0 VALID INV0
      exact IH true true (k_src PUnit.unit) (k_tgt PUnit.unit) fmr0
        (K fmr0 VALID INV0) true true (by intro _; rfl)
        (by intro _; rfl)
  | msim_gettid MSIM_GETTID ps pt fmr k_src k_tgt K =>
      apply _msim'.msim_gettid MSIM_GETTID ps' pt' fmr k_src k_tgt
      intro tid
      exact IH true true (k_src tid) (k_tgt tid) fmr (K tid)
        true true (by intro _; rfl) (by intro _; rfl)
  | msim_call_none MSIM_CALL_NONE ps pt fmr fn varg k_src i_tgt CLOSED FUN =>
      exact _msim'.msim_call_none MSIM_CALL_NONE ps' pt' fmr fn varg
        k_src st_tgt CLOSED FUN
  | msim_spawn_none MSIM_SPAWN_NONE ps pt fmr fn varg k_src i_tgt CLOSED FUN =>
      exact _msim'.msim_spawn_none MSIM_SPAWN_NONE ps' pt' fmr fn varg
        k_src st_tgt CLOSED FUN
  | msim_progress MSIM_PROGRESS st_src st_tgt fmr SIM =>
      have hsrc : ps' = true := SRC rfl
      have htgt : pt' = true := TGT rfl
      subst ps'
      subst pt'
      exact _msim'.msim_progress MSIM_PROGRESS st_src st_tgt fmr SIM

@[rocq_alias _msim_flag_mon]
theorem _msim_flag_mon
    (r : msim_rel.{g,rs,rt} «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (ps pt ps' pt' : Bool)
    (st_src : itree (crisE.{g} «Σ») Rs)
    (st_tgt : itree (crisE.{g} «Σ») Rt)
    (fmr : GRAUR «Σ»)
    (SIM : _msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
      r RR ps pt st_src st_tgt fmr)
    (LES : ps = true -> ps' = true)
    (LET : pt = true -> pt' = true) :
    _msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
      r RR ps' pt' st_src st_tgt fmr := by
  let P : msim_type.{g,rs,rt} «Σ» Rs Rt :=
    fun ps pt sti_src sti_tgt fmr =>
      ∀ ps' pt', (ps = true -> ps' = true) -> (pt = true -> pt' = true) ->
        _msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
          r RR ps' pt' sti_src sti_tgt fmr
  have H :
      _msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
        r RR <5= P := by
    refine _msim_tarski (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) r RR P ?_
    intro ps0 pt0 sti_src0 sti_tgt0 fmr0 IN ps1 pt1 SRC TGT
    apply _msim_intro_hsupd (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) r RR
    intro NODFS NODFT
    exact hsupd_mon _ _ _ (IN NODFS NODFT) (by
      intro fmr1 hstep
      exact _msim'_flag_mon (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) r RR P hstep
        (fun ps pt sti_src sti_tgt fmr hP ps' pt' SRC TGT => hP ps' pt' SRC TGT)
        SRC TGT)
  exact H ps pt st_src st_tgt fmr SIM ps' pt' LES LET

@[rocq_alias msim_flag_mon]
theorem msim_flag_mon
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (ps pt ps' pt' : Bool)
    (st_src : itree (crisE.{g} «Σ») Rs)
    (st_tgt : itree (crisE.{g} «Σ») Rt)
    (fmr : GRAUR «Σ»)
    (SIM : msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
      RR ps pt st_src st_tgt fmr)
    (LES : ps = true -> ps' = true)
    (LET : pt = true -> pt' = true) :
    msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
      RR ps' pt' st_src st_tgt fmr := by
  let gf :=
    _msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
  have hstep :
      gf (upaco8 gf Bot8) RR ps' pt' st_src st_tgt fmr := by
    exact _msim_flag_mon (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) (upaco8 gf Bot8) RR ps pt ps' pt' st_src st_tgt fmr
      (paco8_unfold gf
        (_msim_mon (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist))
        Bot8 Rs Rt RR ps pt st_src st_tgt fmr SIM) LES LET
  exact paco8_fold gf Bot8 Rs Rt RR ps' pt' st_src st_tgt fmr hstep

@[rocq_alias msim_progress_flag]
theorem msim_progress_flag
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (r grel : msim_rel.{g,rs,rt} «Σ»)
    (st_src : itree (crisE.{g} «Σ») Rs)
    (st_tgt : itree (crisE.{g} «Σ») Rt)
    (fmr : GRAUR «Σ»)
    (SIM : gpaco8 (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist))
      (cpn8 (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist)))
      grel grel Rs Rt RR false false st_src st_tgt fmr) :
    gpaco8 (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist))
      (cpn8 (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist)))
      r grel Rs Rt RR true true st_src st_tgt fmr := by
  gstep
  apply _msim_intro_hsupd (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist)
  intro NODFS NODFT
  exact hsupd_incl _ _ (_msim'.msim_progress True.intro st_src st_tgt fmr SIM)

@[rocq_alias msimC]
def msimC (r : msim_rel.{g,rs,rt} «Σ») :
    msim_rel.{g,rs,rt} «Σ» :=
  fun Rs Rt RR ps pt sti_src sti_tgt fmr =>
    hsupd
      (_msim' (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
        r RR (r Rs Rt RR) ps pt sti_src sti_tgt) fmr

@[rocq_alias msimC_mon, paco]
theorem msimC_mon :
    Monotone8 (msimC (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist)) := by
  intro Rs Rt RR ps pt sti_src sti_tgt fmr r r' h LE
  exact hsupd_mon _ _ _ h (by
    intro fmr0 hstep
    exact _msim'_mon (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) r r' RR (r Rs Rt RR) (r' Rs Rt RR) LE
      (fun ps pt sti_src sti_tgt fmr h => LE Rs Rt RR ps pt sti_src sti_tgt fmr h)
      ps pt sti_src sti_tgt fmr0 hstep)

@[rocq_alias msimC_spec]
theorem msimC_spec :
    (msimC (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)) <9=
    gupaco8 (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist))
      (cpn8 (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist))) := by
  apply wrespect8_uclo
  · exact _msim_mon (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
  · refine ⟨?_, ?_⟩
    · exact msimC_mon (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
    · intro l r LER GF Rs Rt RR ps pt sti_src sti_tgt fmr h
      apply _msim_intro_hsupd (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) (rclo8 (msimC (ctx := ctx) (fl_src := fl_src)
          (fl_tgt := fl_tgt) (Ist := Ist)) r) RR
      intro NODFS NODFT
      exact hsupd_mon _ _ _ h (by
        intro fmr0 hstep
        exact _msim'_mon (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) l (rclo8 (msimC (ctx := ctx) (fl_src := fl_src)
            (fl_tgt := fl_tgt) (Ist := Ist)) r) RR
          (l Rs Rt RR)
          (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
            (rclo8 (msimC (ctx := ctx) (fl_src := fl_src)
              (fl_tgt := fl_tgt) (Ist := Ist)) r) RR)
          (by
            intro Rs Rt RR ps pt sti_src sti_tgt fmr hl
            exact rclo8.base (LER Rs Rt RR ps pt sti_src sti_tgt fmr hl))
          (by
            intro ps pt sti_src sti_tgt fmr hl
            exact _msim_mon_auto (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
              (Ist := Ist) r (rclo8 (msimC (ctx := ctx) (fl_src := fl_src)
                (fl_tgt := fl_tgt) (Ist := Ist)) r) RR ps pt sti_src sti_tgt fmr
              (GF Rs Rt RR ps pt sti_src sti_tgt fmr hl)
              (fun Rs Rt RR ps pt sti_src sti_tgt fmr hr => rclo8.base hr))
          ps pt sti_src sti_tgt fmr0 hstep)

@[rocq_alias msim_flagC]
inductive msim_flagC
    (r : msim_rel.{g,rs,rt} «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt) :
    msim_type.{g,rs,rt} «Σ» Rs Rt where
  | msim_flagC_intro
      (ps0 ps1 pt0 pt1 : Bool)
      (st_src : itree (crisE.{g} «Σ») Rs)
      (st_tgt : itree (crisE.{g} «Σ») Rt)
      (fmr : GRAUR «Σ»)
      (SIM : r Rs Rt RR ps0 pt0 st_src st_tgt fmr)
      (SRC : ps0 = true -> ps1 = true)
      (TGT : pt0 = true -> pt1 = true) :
      msim_flagC r RR ps1 pt1 st_src st_tgt fmr

@[rocq_alias msim_flagC_mon, paco]
theorem msim_flagC_mon
    (r1 r2 : msim_rel.{g,rs,rt} «Σ»)
    (LE : r1 <8= r2) :
    (fun Rs Rt RR => msim_flagC («Σ» := «Σ») r1 (Rs := Rs) (Rt := Rt) RR) <8=
    (fun Rs Rt RR => msim_flagC («Σ» := «Σ») r2 (Rs := Rs) (Rt := Rt) RR) := by
  intro Rs Rt RR ps pt sti_src sti_tgt fmr h
  cases h with
  | msim_flagC_intro ps0 ps1 pt0 pt1 sti_src sti_tgt fmr SIM SRC TGT =>
      exact msim_flagC.msim_flagC_intro ps0 ps pt0 pt sti_src sti_tgt fmr
        (LE Rs Rt RR ps0 pt0 sti_src sti_tgt fmr SIM) SRC TGT

@[rocq_alias msim_flagC_spec]
theorem msim_flagC_spec :
    (fun r Rs Rt RR ps pt sti_src sti_tgt fmr =>
      msim_flagC («Σ» := «Σ») r (Rs := Rs) (Rt := Rt) RR ps pt sti_src sti_tgt fmr) <9=
    gupaco8 (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist))
      (cpn8 (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist))) := by
  apply wrespect8_uclo
  · exact _msim_mon (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
  · refine ⟨?_, ?_⟩
    · intro Rs Rt RR ps pt sti_src sti_tgt fmr r1 r2 h LE
      exact msim_flagC_mon r1 r2 LE Rs Rt RR ps pt sti_src sti_tgt fmr h
    · intro l r LER GF Rs Rt RR ps pt sti_src sti_tgt fmr h
      let clo := fun r Rs Rt RR ps pt sti_src sti_tgt fmr =>
        msim_flagC («Σ» := «Σ») r (Rs := Rs) (Rt := Rt) RR ps pt sti_src sti_tgt fmr
      cases h with
      | msim_flagC_intro ps0 ps1 pt0 pt1 sti_src sti_tgt fmr SIM SRC TGT =>
          have base_le : r <8= rclo8 clo r := by
            intro Rs Rt RR ps pt sti_src sti_tgt fmr hr
            exact rclo8.base hr
          have sim_gf :
              _msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
                (Ist := Ist) r RR ps0 pt0 sti_src sti_tgt fmr :=
            GF Rs Rt RR ps0 pt0 sti_src sti_tgt fmr SIM
          have sim_clo :
              _msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
                (Ist := Ist) (rclo8 clo r) RR ps0 pt0 sti_src sti_tgt fmr :=
            _msim_mon (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
              (Ist := Ist) Rs Rt RR ps0 pt0 sti_src sti_tgt fmr r
              (rclo8 clo r) sim_gf base_le
          exact _msim_flag_mon (ctx := ctx) (fl_src := fl_src)
            (fl_tgt := fl_tgt) (Ist := Ist) (rclo8 clo r) RR
            ps0 pt0 ps pt sti_src sti_tgt fmr sim_clo SRC TGT

@[rocq_alias msim_flag_down]
theorem msim_flag_down
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (r grel : msim_rel.{g,rs,rt} «Σ»)
    (ps pt : Bool)
    (st_src : itree (crisE.{g} «Σ») Rs)
    (st_tgt : itree (crisE.{g} «Σ») Rt)
    (fmr : GRAUR «Σ»)
    (SIM : gpaco8 (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist))
      (cpn8 (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist)))
      r grel Rs Rt RR false false st_src st_tgt fmr) :
    gpaco8 (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist))
      (cpn8 (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist)))
      r grel Rs Rt RR ps pt st_src st_tgt fmr := by
  guclo (msim_flagC_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist))
  exact msim_flagC.msim_flagC_intro false ps false pt st_src st_tgt fmr SIM
    (by intro h; cases h) (by intro h; cases h)

private theorem msim_compatible_spec
    (clo : msim_rel.{g,rs,rt} «Σ» -> msim_rel.{g,rs,rt} «Σ»)
    (COMP : compatible8
      (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)) clo) :
    clo <9=
    gupaco8 (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist))
      (cpn8 (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist))) := by
  intro r Rs Rt RR ps pt sti_src sti_tgt fmr PR
  let gf :=
    _msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
  have gf_mon : Monotone8 gf :=
    _msim_mon (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
  have le_cpn : LeTrans8 clo (cpn8 gf) :=
    compatible'8_companion gf clo gf_mon (compat8_compatible' gf clo COMP)
  have hclo : clo (cpn8 gf r) Rs Rt RR ps pt sti_src sti_tgt fmr :=
    COMP.compat8_mon Rs Rt RR ps pt sti_src sti_tgt fmr r (cpn8 gf r) PR
      (cpn8_base gf gf_mon r)
  have hcpn : cpn8 gf r Rs Rt RR ps pt sti_src sti_tgt fmr :=
    cpn8_clo gf clo gf_mon r le_cpn Rs Rt RR ps pt sti_src sti_tgt fmr hclo
  exact gpaco8_clo gf (cpn8 gf) r r Rs Rt RR ps pt sti_src sti_tgt fmr hcpn

@[rocq_alias msim_extendC]
inductive msim_extendC
    (r : msim_rel.{g,rs,rt} «Σ») :
    msim_rel.{g,rs,rt} «Σ» where
  | msim_extendC_intro
      {Rs : Type rs} {Rt : Type rt}
      (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
      (ps pt : Bool)
      (sti_src : itree (crisE.{g} «Σ») Rs)
      (sti_tgt : itree (crisE.{g} «Σ») Rt)
      (fmr fmr' : GRAUR «Σ»)
      (SIM : r Rs Rt RR ps pt sti_src sti_tgt fmr)
      (EXT : fmr ≼ fmr') :
      msim_extendC r Rs Rt RR ps pt sti_src sti_tgt fmr'

@[rocq_alias msim_extendC_mon, paco]
theorem msim_extendC_mon
    (r1 r2 : msim_rel.{g,rs,rt} «Σ»)
    (LE : r1 <8= r2) :
    msim_extendC («Σ» := «Σ») r1 <8= msim_extendC («Σ» := «Σ») r2 := by
  intro Rs Rt RR ps pt sti_src sti_tgt fmr PR
  cases PR with
  | msim_extendC_intro RR ps pt sti_src sti_tgt fmr0 fmr SIM EXT =>
      exact msim_extendC.msim_extendC_intro RR ps pt sti_src sti_tgt fmr0 fmr
        (LE Rs Rt RR ps pt sti_src sti_tgt fmr0 SIM) EXT

@[rocq_alias msim_extendC_compatible]
theorem msim_extendC_compatible :
    compatible8
      (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist))
      (msim_extendC («Σ» := «Σ»)) := by
  refine ⟨?_, ?_⟩
  · intro Rs Rt RR ps pt sti_src sti_tgt fmr r1 r2 PR LE
    exact msim_extendC_mon r1 r2 LE Rs Rt RR ps pt sti_src sti_tgt fmr PR
  · intro r Rs Rt RR ps pt sti_src sti_tgt fmr' PR
    cases PR with
    | msim_extendC_intro RR ps pt sti_src sti_tgt fmr fmr' SIM EXT =>
        let clo := msim_extendC («Σ» := «Σ»)
        have base_le : r <8= clo r := by
          intro Rs Rt RR ps pt sti_src sti_tgt fmr hr
          exact msim_extendC.msim_extendC_intro RR ps pt sti_src sti_tgt fmr fmr hr
            (inc_refl fmr)
        cases SIM with
        | msim_intro fmr0 IN UPD =>
            apply _msim_intro_hsupd (ctx := ctx) (fl_src := fl_src)
              (fl_tgt := fl_tgt) (Ist := Ist) (clo r) RR
            intro NODFS NODFT
            have hbase :
                hsupd
                  (_msim' (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
                    (Ist := Ist) (clo r) RR
                    (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
                      (Ist := Ist) (clo r) RR) ps pt sti_src sti_tgt) fmr := by
              intro WF
              refine ⟨fmr0 NODFS NODFT WF, ?_, UPD NODFS NODFT WF⟩
              exact _msim'_mon (ctx := ctx) (fl_src := fl_src)
                (fl_tgt := fl_tgt) (Ist := Ist) r (clo r) RR
                (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
                  (Ist := Ist) r RR)
                (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
                  (Ist := Ist) (clo r) RR)
                base_le
                (fun ps pt sti_src sti_tgt fmr h =>
                  _msim_mon_auto (ctx := ctx) (fl_src := fl_src)
                    (fl_tgt := fl_tgt) (Ist := Ist) r (clo r) RR ps pt
                    sti_src sti_tgt fmr h base_le)
                ps pt sti_src sti_tgt (fmr0 NODFS NODFT WF)
                (IN NODFS NODFT WF)
            exact hsupd_extends _ _ _ hbase EXT

@[rocq_alias msim_extendC_spec]
theorem msim_extendC_spec :
    (msim_extendC («Σ» := «Σ»)) <9=
    gupaco8 (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist))
      (cpn8 (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist))) :=
  msim_compatible_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) (msim_extendC («Σ» := «Σ»))
    (msim_extendC_compatible (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist))

@[rocq_alias msim_wfC]
inductive msim_wfC
    (r : msim_rel.{g,rs,rt} «Σ») :
    msim_rel.{g,rs,rt} «Σ» where
  | msim_wfC_intro
      {Rs : Type rs} {Rt : Type rt}
      (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
      (ps pt : Bool)
      (sti_src : itree (crisE.{g} «Σ») Rs)
      (sti_tgt : itree (crisE.{g} «Σ») Rt)
      (fmr : GRAUR «Σ»)
      (SIM : ✓ fmr -> r Rs Rt RR ps pt sti_src sti_tgt fmr) :
      msim_wfC r Rs Rt RR ps pt sti_src sti_tgt fmr

@[rocq_alias msim_wfC_mon, paco]
theorem msim_wfC_mon
    (r1 r2 : msim_rel.{g,rs,rt} «Σ»)
    (LE : r1 <8= r2) :
    msim_wfC («Σ» := «Σ») r1 <8= msim_wfC («Σ» := «Σ») r2 := by
  intro Rs Rt RR ps pt sti_src sti_tgt fmr PR
  cases PR with
  | msim_wfC_intro RR ps pt sti_src sti_tgt fmr SIM =>
      exact msim_wfC.msim_wfC_intro RR ps pt sti_src sti_tgt fmr
        (fun WF => LE Rs Rt RR ps pt sti_src sti_tgt fmr (SIM WF))

@[rocq_alias msim_wfC_compatible]
theorem msim_wfC_compatible :
    compatible8
      (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist))
      (msim_wfC («Σ» := «Σ»)) := by
  refine ⟨?_, ?_⟩
  · intro Rs Rt RR ps pt sti_src sti_tgt fmr r1 r2 PR LE
    exact msim_wfC_mon r1 r2 LE Rs Rt RR ps pt sti_src sti_tgt fmr PR
  · intro r Rs Rt RR ps pt sti_src sti_tgt fmr PR
    cases PR with
    | msim_wfC_intro RR ps pt sti_src sti_tgt fmr SIM =>
        let clo := msim_wfC («Σ» := «Σ»)
        have base_le : r <8= clo r := by
          intro Rs Rt RR ps pt sti_src sti_tgt fmr hr
          exact msim_wfC.msim_wfC_intro RR ps pt sti_src sti_tgt fmr (fun _ => hr)
        apply _msim_intro_hsupd (ctx := ctx) (fl_src := fl_src)
          (fl_tgt := fl_tgt) (Ist := Ist) (clo r) RR
        intro NODFS NODFT
        apply hsupd_wf
        intro WF
        cases SIM WF with
        | msim_intro fmr0 IN UPD =>
            intro WF'
            refine ⟨fmr0 NODFS NODFT WF', ?_, UPD NODFS NODFT WF'⟩
            exact _msim'_mon (ctx := ctx) (fl_src := fl_src)
              (fl_tgt := fl_tgt) (Ist := Ist) r (clo r) RR
              (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
                (Ist := Ist) r RR)
              (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
                (Ist := Ist) (clo r) RR)
              base_le
              (fun ps pt sti_src sti_tgt fmr h =>
                _msim_mon_auto (ctx := ctx) (fl_src := fl_src)
                  (fl_tgt := fl_tgt) (Ist := Ist) r (clo r) RR ps pt
                  sti_src sti_tgt fmr h base_le)
              ps pt sti_src sti_tgt (fmr0 NODFS NODFT WF')
              (IN NODFS NODFT WF')

@[rocq_alias msim_wfC_spec]
theorem msim_wfC_spec :
    (msim_wfC («Σ» := «Σ»)) <9=
    gupaco8 (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist))
      (cpn8 (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist))) :=
  msim_compatible_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) (msim_wfC («Σ» := «Σ»))
    (msim_wfC_compatible (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist))

@[rocq_alias msim_updateC]
inductive msim_updateC
    (r : msim_rel.{g,rs,rt} «Σ») :
    msim_rel.{g,rs,rt} «Σ» where
  | msim_updateC_intro
      {Rs : Type rs} {Rt : Type rt}
      (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
      (ps pt : Bool)
      (sti_src : itree (crisE.{g} «Σ») Rs)
      (sti_tgt : itree (crisE.{g} «Σ») Rt)
      (fmr : GRAUR «Σ»)
      (SIM : hsupd (r Rs Rt RR ps pt sti_src sti_tgt) fmr) :
      msim_updateC r Rs Rt RR ps pt sti_src sti_tgt fmr

@[rocq_alias msim_updateC_mon, paco]
theorem msim_updateC_mon
    (r1 r2 : msim_rel.{g,rs,rt} «Σ»)
    (LE : r1 <8= r2) :
    msim_updateC («Σ» := «Σ») r1 <8= msim_updateC («Σ» := «Σ») r2 := by
  intro Rs Rt RR ps pt sti_src sti_tgt fmr PR
  cases PR with
  | msim_updateC_intro RR ps pt sti_src sti_tgt fmr SIM =>
      exact msim_updateC.msim_updateC_intro RR ps pt sti_src sti_tgt fmr
        (hsupd_mon _ _ _ SIM (fun fmr h => LE Rs Rt RR ps pt sti_src sti_tgt fmr h))

@[rocq_alias msim_updateC_compatible]
theorem msim_updateC_compatible :
    compatible8
      (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist))
      (msim_updateC («Σ» := «Σ»)) := by
  refine ⟨?_, ?_⟩
  · intro Rs Rt RR ps pt sti_src sti_tgt fmr r1 r2 PR LE
    exact msim_updateC_mon r1 r2 LE Rs Rt RR ps pt sti_src sti_tgt fmr PR
  · intro r Rs Rt RR ps pt sti_src sti_tgt fmr PR
    cases PR with
    | msim_updateC_intro RR ps pt sti_src sti_tgt fmr SIM =>
        let clo := msim_updateC («Σ» := «Σ»)
        have base_le : r <8= clo r := by
          intro Rs Rt RR ps pt sti_src sti_tgt fmr hr
          exact msim_updateC.msim_updateC_intro RR ps pt sti_src sti_tgt fmr
            (hsupd_incl _ _ hr)
        apply _msim_intro_hsupd (ctx := ctx) (fl_src := fl_src)
          (fl_tgt := fl_tgt) (Ist := Ist) (clo r) RR
        intro NODFS NODFT
        apply hsupd_merge
        exact hsupd_mon _ _ _ SIM (by
          intro fmr0 hsim
          cases hsim with
          | msim_intro fmr1 IN UPD =>
              intro WF
              refine ⟨fmr1 NODFS NODFT WF, ?_, UPD NODFS NODFT WF⟩
              exact _msim'_mon (ctx := ctx) (fl_src := fl_src)
                (fl_tgt := fl_tgt) (Ist := Ist) r (clo r) RR
                (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
                  (Ist := Ist) r RR)
                (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
                  (Ist := Ist) (clo r) RR)
                base_le
                (fun ps pt sti_src sti_tgt fmr h =>
                  _msim_mon_auto (ctx := ctx) (fl_src := fl_src)
                    (fl_tgt := fl_tgt) (Ist := Ist) r (clo r) RR ps pt
                    sti_src sti_tgt fmr h base_le)
                ps pt sti_src sti_tgt (fmr1 NODFS NODFT WF)
                (IN NODFS NODFT WF))

@[rocq_alias msim_updateC_spec]
theorem msim_updateC_spec :
    (msim_updateC («Σ» := «Σ»)) <9=
    gupaco8 (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist))
      (cpn8 (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist))) :=
  msim_compatible_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist) (msim_updateC («Σ» := «Σ»))
    (msim_updateC_compatible (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist))

private theorem msim_frame_assoc_bupd
    (fmr : GRAUR «Σ») (P Q R : iProp «Σ»)
    (H : (Own fmr : iProp «Σ») ⊢ iprop(|==> (P ∗ (Q ∗ R)))) :
    (Own fmr : iProp «Σ») ⊢ iprop(|==> ((P ∗ Q) ∗ R)) := by
  iintro Hown
  imod H $$ Hown with ⟨HP, ⟨HQ, HR⟩⟩
  imodintro
  isplitl [HP HQ]
  · isplitl [HP]
    · iexact HP
    · iexact HQ
  · iexact HR

private theorem msim_frame_entails_bupd
    (fmr : GRAUR «Σ») (P : iProp «Σ»)
    (H : (Own fmr : iProp «Σ») ⊢ P) :
    (Own fmr : iProp «Σ») ⊢ iprop(|==> P) := by
  iintro Hown
  ihave HP := H $$ Hown
  imodintro
  iexact HP

private theorem msim_frame_split_ctx
    (fmr fmr1 fmr2 : GRAUR «Σ») (CTX : iProp «Σ»)
    (Hsplit : (Own fmr : iProp «Σ») ⊢ iprop(|==> (Own fmr1 ∗ Own fmr2)))
    (Hctx : (Own fmr2 : iProp «Σ») ⊢ CTX) :
    (Own fmr : iProp «Σ») ⊢ iprop(|==> (Own fmr1 ∗ CTX)) := by
  iintro Hown
  imod Hsplit $$ Hown with ⟨H1, H2⟩
  ihave HC := Hctx $$ H2
  imodintro
  isplitl [H1]
  · iexact H1
  · iexact HC

private theorem msim_frame_ctx_valid
    (fmr fmrc : GRAUR «Σ») (CTX : iProp «Σ»)
    (UPD : (Own fmrc : iProp «Σ») ⊢ iprop(|==> (Own fmr ∗ CTX)))
    (WF : ✓ fmrc) : ✓ fmr := by
  apply Own_wand_valid (a1 := fmrc) (a2 := fmr) (VALID := WF)
  iintro H
  imod UPD $$ H with ⟨F, _⟩
  iexact F

private theorem msim_frame_ctx_update
    (fmr fmr' fmrc : GRAUR «Σ») (CTX : iProp «Σ»)
    (UPD' : (Own fmr : iProp «Σ») ⊢ iprop(|==> Own fmr'))
    (UPD : (Own fmrc : iProp «Σ») ⊢ iprop(|==> (Own fmr ∗ CTX))) :
    (Own fmrc : iProp «Σ») ⊢ iprop(|==> (Own fmr' ∗ CTX)) := by
  iintro H
  imod UPD $$ H with ⟨F, C⟩
  imod UPD' $$ F with F'
  imodintro
  isplitl [F']
  · iexact F'
  · iexact C

private theorem msim_frame_ret
    (fmr fmrc : GRAUR «Σ») (CTX RR : iProp «Σ»)
    (UPD : (Own fmrc : iProp «Σ») ⊢ iprop(|==> (Own fmr ∗ CTX)))
    («RET» : (Own fmr : iProp «Σ») ⊢ iprop(|==> (CTX -∗ RR))) :
    (Own fmrc : iProp «Σ») ⊢ iprop(|==> RR) := by
  iintro H
  imod UPD $$ H with ⟨F, C⟩
  imod «RET» $$ F with W
  imodintro
  iapply W
  iexact C

private theorem msim_frame_inv
    (fmr fmrc : GRAUR «Σ») (CTX I FR : iProp «Σ»)
    (UPD : (Own fmrc : iProp «Σ») ⊢ iprop(|==> (Own fmr ∗ CTX)))
    (INV : (Own fmr : iProp «Σ») ⊢ iprop(|==> (I ∗ FR))) :
    (Own fmrc : iProp «Σ») ⊢ iprop(|==> (I ∗ (FR ∗ CTX))) := by
  iintro H
  imod UPD $$ H with ⟨F, C⟩
  imod INV $$ F with ⟨Ih, FRh⟩
  imodintro
  isplitl [Ih]
  · iexact Ih
  · isplitl [FRh]
    · iexact FRh
    · iexact C

private theorem msim_frame_cur
    (fmr fmrc : GRAUR «Σ») (CTX FMR : iProp «Σ»)
    (UPD : (Own fmrc : iProp «Σ») ⊢ iprop(|==> (Own fmr ∗ CTX)))
    (CUR : (Own fmr : iProp «Σ») ⊢ iprop(|==> FMR)) :
    (Own fmrc : iProp «Σ») ⊢ iprop(|==> (FMR ∗ CTX)) := by
  iintro H
  imod UPD $$ H with ⟨F, C⟩
  imod CUR $$ F with HF
  imodintro
  isplitl [HF]
  · iexact HF
  · iexact C

private theorem msim_frame_cur_sep
    (fmr fmrc : GRAUR «Σ») (CTX P FMR : iProp «Σ»)
    (UPD : (Own fmrc : iProp «Σ») ⊢ iprop(|==> (Own fmr ∗ CTX)))
    (CUR : (Own fmr : iProp «Σ») ⊢ iprop(|==> (P ∗ FMR))) :
    (Own fmrc : iProp «Σ») ⊢ iprop(|==> (P ∗ (FMR ∗ CTX))) := by
  iintro H
  imod UPD $$ H with ⟨F, C⟩
  imod CUR $$ F with ⟨HP, HF⟩
  imodintro
  isplitl [HP]
  · iexact HP
  · isplitl [HF]
    · iexact HF
    · iexact C

@[rocq_alias msim_frameC]
inductive msim_frameC
    (r : msim_rel.{g,rs,rt} «Σ») :
    msim_rel.{g,rs,rt} «Σ» where
  | msim_frameC_intro
      {Rs : Type rs} {Rt : Type rt}
      (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
      (ps pt : Bool)
      (sti_src : itree (crisE.{g} «Σ») Rs)
      (sti_tgt : itree (crisE.{g} «Σ») Rt)
      (fmr fmrc : GRAUR «Σ»)
      (CTX : iProp «Σ»)
      (SIM : r Rs Rt (fun s t => iprop(CTX -∗ RR s t))
        ps pt sti_src sti_tgt fmr)
      (UPD : (Own fmrc : iProp «Σ») ⊢ iprop(|==> (Own fmr ∗ CTX))) :
      msim_frameC r Rs Rt RR ps pt sti_src sti_tgt fmrc

@[rocq_alias msim_frameC_mon, paco]
theorem msim_frameC_mon
    (r1 r2 : msim_rel.{g,rs,rt} «Σ»)
    (LE : r1 <8= r2) :
    msim_frameC («Σ» := «Σ») r1 <8= msim_frameC («Σ» := «Σ») r2 := by
  intro Rs Rt RR ps pt sti_src sti_tgt fmr PR
  cases PR with
  | msim_frameC_intro RR ps pt sti_src sti_tgt fmr0 fmrc CTX SIM UPD =>
      exact msim_frameC.msim_frameC_intro RR ps pt sti_src sti_tgt fmr0 fmr CTX
        (LE Rs Rt (fun s t => iprop(CTX -∗ RR s t))
          ps pt sti_src sti_tgt fmr0 SIM) UPD

@[rocq_alias msim_frameC_compatible]
theorem msim_frameC_compatible :
    compatible8
      (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist))
      (msim_frameC («Σ» := «Σ»)) := by
  refine ⟨?_, ?_⟩
  · intro Rs Rt RR ps pt sti_src sti_tgt fmr r1 r2 PR LE
    exact msim_frameC_mon r1 r2 LE Rs Rt RR ps pt sti_src sti_tgt fmr PR
  · intro r Rs Rt RR ps pt sti_src sti_tgt fmrc PR
    cases PR with
    | msim_frameC_intro RR ps pt sti_src sti_tgt fmr fmrc CTX SIM UPD =>
        let gf :=
          _msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
            (Ist := Ist)
        let clo := msim_frameC («Σ» := «Σ»)
        let RRw : retr_type «Σ» Rs Rt :=
          fun s t => iprop(CTX -∗ RR s t)
        let P : msim_type «Σ» Rs Rt :=
          fun ps pt sti_src sti_tgt fmr =>
            ∀ fmrc, ((Own fmrc : iProp «Σ») ⊢ iprop(|==> (Own fmr ∗ CTX))) ->
              gf (clo r) RR ps pt sti_src sti_tgt fmrc
        refine _msim_tarski (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) r RRw P ?_ ps pt sti_src sti_tgt fmr SIM fmrc UPD
        intro ps0 pt0 sti_src0 sti_tgt0 fmr0 IN fmrc0 UPD0
        apply _msim_intro_hsupd (ctx := ctx) (fl_src := fl_src)
          (fl_tgt := fl_tgt) (Ist := Ist) (clo r) RR
        intro NODFS NODFT WF
        have WF0 : ✓ fmr0 := msim_frame_ctx_valid fmr0 fmrc0 CTX UPD0 WF
        rcases IN NODFS NODFT WF0 with ⟨fmr1, STEP, UPD1⟩
        have UPD2 : (Own fmrc0 : iProp «Σ») ⊢ iprop(|==> (Own fmr1 ∗ CTX)) :=
          msim_frame_ctx_update fmr0 fmr1 fmrc0 CTX UPD1 UPD0
        refine ⟨fmrc0, ?_, BIUpdate.intro⟩
        cases STEP with
        | msim_ret MSIM_RET ps0 pt0 fmr1 v_src v_tgt «RET» =>
            exact _msim'.msim_ret MSIM_RET ps0 pt0 fmrc0 v_src v_tgt
              (msim_frame_ret fmr1 fmrc0 CTX (RR v_src v_tgt) UPD2 «RET»)
        | msim_call MSIM_CALL ps0 pt0 fmr1 fn varg k_src k_tgt FR INV K =>
            apply _msim'.msim_call MSIM_CALL ps0 pt0 fmrc0 fn varg k_src k_tgt
              iprop(FR ∗ CTX)
              (msim_frame_inv fmr1 fmrc0 CTX Ist FR UPD2 INV)
            intro vret fmrc' VALID INV'
            have INVassoc :
                (Own fmrc' : iProp «Σ») ⊢ iprop(|==> ((Ist ∗ FR) ∗ CTX)) :=
              msim_frame_assoc_bupd fmrc' Ist FR CTX INV'
            rcases Own_bupd_split INVassoc VALID with
              ⟨fmrL, fmrR, Hsplit, Hleft, Hctx, Hvalid⟩
            have WFL : ✓ fmrL := Discrete.CMRA.valid_op_left Hvalid
            have INVorig : (Own fmrL : iProp «Σ») ⊢ iprop(|==> (Ist ∗ FR)) :=
              msim_frame_entails_bupd fmrL iprop(Ist ∗ FR) Hleft
            have UPDctx : (Own fmrc' : iProp «Σ») ⊢ iprop(|==> (Own fmrL ∗ CTX)) :=
              msim_frame_split_ctx fmrc' fmrL fmrR CTX Hsplit Hctx
            exact K vret fmrL WFL INVorig fmrc' UPDctx
        | msim_io MSIM_IO ps0 pt0 fmr1 I O fn varg k_src k_tgt K =>
            apply _msim'.msim_io MSIM_IO ps0 pt0 fmrc0 I O fn varg k_src k_tgt
            intro vret
            exact K vret fmrc0 UPD2
        | msim_inline_src MSIM_INLINE_SRC ps0 pt0 fmr1 fn f varg k_src i_tgt FUN K =>
            exact _msim'.msim_inline_src MSIM_INLINE_SRC ps0 pt0 fmrc0 fn f
              varg k_src sti_tgt0 FUN (K fmrc0 UPD2)
        | msim_inline_tgt MSIM_INLINE_TGT ps0 pt0 fmr1 fn f varg i_src k_tgt FUN K =>
            exact _msim'.msim_inline_tgt MSIM_INLINE_TGT ps0 pt0 fmrc0 fn f
              varg sti_src0 k_tgt FUN (K fmrc0 UPD2)
        | msim_tau_src MSIM_TAU_SRC ps0 pt0 fmr1 i_src i_tgt K =>
            exact _msim'.msim_tau_src MSIM_TAU_SRC ps0 pt0 fmrc0 i_src sti_tgt0
              (K fmrc0 UPD2)
        | msim_tau_tgt MSIM_TAU_TGT ps0 pt0 fmr1 i_src i_tgt K =>
            exact _msim'.msim_tau_tgt MSIM_TAU_TGT ps0 pt0 fmrc0 sti_src0 i_tgt
              (K fmrc0 UPD2)
        | msim_choose_src MSIM_CHOOSE_SRC ps0 pt0 fmr1 X x k_src i_tgt K =>
            exact _msim'.msim_choose_src MSIM_CHOOSE_SRC ps0 pt0 fmrc0 X x
              k_src sti_tgt0 (K fmrc0 UPD2)
        | msim_choose_tgt MSIM_CHOOSE_TGT ps0 pt0 fmr1 X i_src k_tgt K =>
            apply _msim'.msim_choose_tgt MSIM_CHOOSE_TGT ps0 pt0 fmrc0 X sti_src0 k_tgt
            intro x
            exact K x fmrc0 UPD2
        | msim_take_src MSIM_TAKE_SRC ps0 pt0 fmr1 X k_src i_tgt K =>
            apply _msim'.msim_take_src MSIM_TAKE_SRC ps0 pt0 fmrc0 X k_src sti_tgt0
            intro x
            exact K x fmrc0 UPD2
        | msim_take_tgt MSIM_TAKE_TGT ps0 pt0 fmr1 X x i_src k_tgt K =>
            exact _msim'.msim_take_tgt MSIM_TAKE_TGT ps0 pt0 fmrc0 X x sti_src0
              k_tgt (K fmrc0 UPD2)
        | msim_sput_src MSIM_SPUT_SRC ps0 pt0 fmr1 FMR k_src i_tgt k v v' CUR K =>
            apply _msim'.msim_sput_src MSIM_SPUT_SRC ps0 pt0 fmrc0
              iprop(FMR ∗ CTX) k_src sti_tgt0 k v v'
              (msim_frame_cur_sep fmr1 fmrc0 CTX (k ↦src v) FMR UPD2 CUR)
            intro fmrc' VALID NEW
            have NEWassoc :
                (Own fmrc' : iProp «Σ») ⊢
                  iprop(|==> (((k ↦src v') ∗ FMR) ∗ CTX)) :=
              msim_frame_assoc_bupd fmrc' (k ↦src v') FMR CTX NEW
            rcases Own_bupd_split NEWassoc VALID with
              ⟨fmrL, fmrR, Hsplit, Hleft, Hctx, Hvalid⟩
            have WFL : ✓ fmrL := Discrete.CMRA.valid_op_left Hvalid
            have NEWorig :
                (Own fmrL : iProp «Σ») ⊢ iprop(|==> ((k ↦src v') ∗ FMR)) :=
              msim_frame_entails_bupd fmrL iprop((k ↦src v') ∗ FMR) Hleft
            have UPDctx : (Own fmrc' : iProp «Σ») ⊢ iprop(|==> (Own fmrL ∗ CTX)) :=
              msim_frame_split_ctx fmrc' fmrL fmrR CTX Hsplit Hctx
            exact K fmrL WFL NEWorig fmrc' UPDctx
        | msim_sput_tgt MSIM_SPUT_TGT ps0 pt0 fmr1 FMR i_src k_tgt k v v' CUR K =>
            apply _msim'.msim_sput_tgt MSIM_SPUT_TGT ps0 pt0 fmrc0
              iprop(FMR ∗ CTX) sti_src0 k_tgt k v v'
              (msim_frame_cur_sep fmr1 fmrc0 CTX (k ↦tgt v) FMR UPD2 CUR)
            intro fmrc' VALID NEW
            have NEWassoc :
                (Own fmrc' : iProp «Σ») ⊢
                  iprop(|==> (((k ↦tgt v') ∗ FMR) ∗ CTX)) :=
              msim_frame_assoc_bupd fmrc' (k ↦tgt v') FMR CTX NEW
            rcases Own_bupd_split NEWassoc VALID with
              ⟨fmrL, fmrR, Hsplit, Hleft, Hctx, Hvalid⟩
            have WFL : ✓ fmrL := Discrete.CMRA.valid_op_left Hvalid
            have NEWorig :
                (Own fmrL : iProp «Σ») ⊢ iprop(|==> ((k ↦tgt v') ∗ FMR)) :=
              msim_frame_entails_bupd fmrL iprop((k ↦tgt v') ∗ FMR) Hleft
            have UPDctx : (Own fmrc' : iProp «Σ») ⊢ iprop(|==> (Own fmrL ∗ CTX)) :=
              msim_frame_split_ctx fmrc' fmrL fmrR CTX Hsplit Hctx
            exact K fmrL WFL NEWorig fmrc' UPDctx
        | msim_sget_src MSIM_SGET_SRC ps0 pt0 fmr1 FMR k_src i_tgt k v CUR K =>
            apply _msim'.msim_sget_src MSIM_SGET_SRC ps0 pt0 fmrc0
              iprop(FMR ∗ CTX) k_src sti_tgt0 k v
              (msim_frame_cur_sep fmr1 fmrc0 CTX (k ↦src v) FMR UPD2 CUR)
            intro fmrc' VALID NEW
            have NEWassoc :
                (Own fmrc' : iProp «Σ») ⊢
                  iprop(|==> (((k ↦src v) ∗ FMR) ∗ CTX)) :=
              msim_frame_assoc_bupd fmrc' (k ↦src v) FMR CTX NEW
            rcases Own_bupd_split NEWassoc VALID with
              ⟨fmrL, fmrR, Hsplit, Hleft, Hctx, Hvalid⟩
            have WFL : ✓ fmrL := Discrete.CMRA.valid_op_left Hvalid
            have NEWorig :
                (Own fmrL : iProp «Σ») ⊢ iprop(|==> ((k ↦src v) ∗ FMR)) :=
              msim_frame_entails_bupd fmrL iprop((k ↦src v) ∗ FMR) Hleft
            have UPDctx : (Own fmrc' : iProp «Σ») ⊢ iprop(|==> (Own fmrL ∗ CTX)) :=
              msim_frame_split_ctx fmrc' fmrL fmrR CTX Hsplit Hctx
            exact K fmrL WFL NEWorig fmrc' UPDctx
        | msim_sget_tgt MSIM_SGET_TGT ps0 pt0 fmr1 FMR i_src k_tgt k v CUR K =>
            apply _msim'.msim_sget_tgt MSIM_SGET_TGT ps0 pt0 fmrc0
              iprop(FMR ∗ CTX) sti_src0 k_tgt k v
              (msim_frame_cur_sep fmr1 fmrc0 CTX (k ↦tgt v) FMR UPD2 CUR)
            intro fmrc' VALID NEW
            have NEWassoc :
                (Own fmrc' : iProp «Σ») ⊢
                  iprop(|==> (((k ↦tgt v) ∗ FMR) ∗ CTX)) :=
              msim_frame_assoc_bupd fmrc' (k ↦tgt v) FMR CTX NEW
            rcases Own_bupd_split NEWassoc VALID with
              ⟨fmrL, fmrR, Hsplit, Hleft, Hctx, Hvalid⟩
            have WFL : ✓ fmrL := Discrete.CMRA.valid_op_left Hvalid
            have NEWorig :
                (Own fmrL : iProp «Σ») ⊢ iprop(|==> ((k ↦tgt v) ∗ FMR)) :=
              msim_frame_entails_bupd fmrL iprop((k ↦tgt v) ∗ FMR) Hleft
            have UPDctx : (Own fmrc' : iProp «Σ») ⊢ iprop(|==> (Own fmrL ∗ CTX)) :=
              msim_frame_split_ctx fmrc' fmrL fmrR CTX Hsplit Hctx
            exact K fmrL WFL NEWorig fmrc' UPDctx
        | msim_sput_src_uninit MSIM_SPUT_SRC_UNINIT ps0 pt0 fmr1 FMR k_src i_tgt k v' CUR K =>
            apply _msim'.msim_sput_src_uninit MSIM_SPUT_SRC_UNINIT ps0 pt0 fmrc0
              iprop(FMR ∗ CTX) k_src sti_tgt0 k v'
              (msim_frame_cur_sep fmr1 fmrc0 CTX (uninit_src k) FMR UPD2 CUR)
            intro fmrc' VALID NEW
            have NEWassoc :
                (Own fmrc' : iProp «Σ») ⊢
                  iprop(|==> (((k ↦src v') ∗ FMR) ∗ CTX)) :=
              msim_frame_assoc_bupd fmrc' (k ↦src v') FMR CTX NEW
            rcases Own_bupd_split NEWassoc VALID with
              ⟨fmrL, fmrR, Hsplit, Hleft, Hctx, Hvalid⟩
            have WFL : ✓ fmrL := Discrete.CMRA.valid_op_left Hvalid
            have NEWorig :
                (Own fmrL : iProp «Σ») ⊢ iprop(|==> ((k ↦src v') ∗ FMR)) :=
              msim_frame_entails_bupd fmrL iprop((k ↦src v') ∗ FMR) Hleft
            have UPDctx : (Own fmrc' : iProp «Σ») ⊢ iprop(|==> (Own fmrL ∗ CTX)) :=
              msim_frame_split_ctx fmrc' fmrL fmrR CTX Hsplit Hctx
            exact K fmrL WFL NEWorig fmrc' UPDctx
        | msim_sput_tgt_uninit MSIM_SPUT_TGT_UNINIT ps0 pt0 fmr1 FMR i_src k_tgt k v' CUR K =>
            apply _msim'.msim_sput_tgt_uninit MSIM_SPUT_TGT_UNINIT ps0 pt0 fmrc0
              iprop(FMR ∗ CTX) sti_src0 k_tgt k v'
              (msim_frame_cur_sep fmr1 fmrc0 CTX (uninit_tgt k) FMR UPD2 CUR)
            intro fmrc' VALID NEW
            have NEWassoc :
                (Own fmrc' : iProp «Σ») ⊢
                  iprop(|==> (((k ↦tgt v') ∗ FMR) ∗ CTX)) :=
              msim_frame_assoc_bupd fmrc' (k ↦tgt v') FMR CTX NEW
            rcases Own_bupd_split NEWassoc VALID with
              ⟨fmrL, fmrR, Hsplit, Hleft, Hctx, Hvalid⟩
            have WFL : ✓ fmrL := Discrete.CMRA.valid_op_left Hvalid
            have NEWorig :
                (Own fmrL : iProp «Σ») ⊢ iprop(|==> ((k ↦tgt v') ∗ FMR)) :=
              msim_frame_entails_bupd fmrL iprop((k ↦tgt v') ∗ FMR) Hleft
            have UPDctx : (Own fmrc' : iProp «Σ») ⊢ iprop(|==> (Own fmrL ∗ CTX)) :=
              msim_frame_split_ctx fmrc' fmrL fmrR CTX Hsplit Hctx
            exact K fmrL WFL NEWorig fmrc' UPDctx
        | msim_sget_src_uninit MSIM_SGET_SRC_UNINIT ps0 pt0 fmr1 FMR k_src i_tgt k CUR K =>
            apply _msim'.msim_sget_src_uninit MSIM_SGET_SRC_UNINIT ps0 pt0 fmrc0
              iprop(FMR ∗ CTX) k_src sti_tgt0 k
              (msim_frame_cur_sep fmr1 fmrc0 CTX (uninit_src k) FMR UPD2 CUR)
            intro fmrc' VALID NEW
            have NEWassoc :
                (Own fmrc' : iProp «Σ») ⊢
                  iprop(|==> ((uninit_src k ∗ FMR) ∗ CTX)) :=
              msim_frame_assoc_bupd fmrc' (uninit_src k) FMR CTX NEW
            rcases Own_bupd_split NEWassoc VALID with
              ⟨fmrL, fmrR, Hsplit, Hleft, Hctx, Hvalid⟩
            have WFL : ✓ fmrL := Discrete.CMRA.valid_op_left Hvalid
            have NEWorig :
                (Own fmrL : iProp «Σ») ⊢ iprop(|==> (uninit_src k ∗ FMR)) :=
              msim_frame_entails_bupd fmrL iprop(uninit_src k ∗ FMR) Hleft
            have UPDctx : (Own fmrc' : iProp «Σ») ⊢ iprop(|==> (Own fmrL ∗ CTX)) :=
              msim_frame_split_ctx fmrc' fmrL fmrR CTX Hsplit Hctx
            exact K fmrL WFL NEWorig fmrc' UPDctx
        | msim_sget_tgt_uninit MSIM_SGET_TGT_UNINIT ps0 pt0 fmr1 FMR i_src k_tgt k CUR K =>
            apply _msim'.msim_sget_tgt_uninit MSIM_SGET_TGT_UNINIT ps0 pt0 fmrc0
              iprop(FMR ∗ CTX) sti_src0 k_tgt k
              (msim_frame_cur_sep fmr1 fmrc0 CTX (uninit_tgt k) FMR UPD2 CUR)
            intro fmrc' VALID NEW
            have NEWassoc :
                (Own fmrc' : iProp «Σ») ⊢
                  iprop(|==> ((uninit_tgt k ∗ FMR) ∗ CTX)) :=
              msim_frame_assoc_bupd fmrc' (uninit_tgt k) FMR CTX NEW
            rcases Own_bupd_split NEWassoc VALID with
              ⟨fmrL, fmrR, Hsplit, Hleft, Hctx, Hvalid⟩
            have WFL : ✓ fmrL := Discrete.CMRA.valid_op_left Hvalid
            have NEWorig :
                (Own fmrL : iProp «Σ») ⊢ iprop(|==> (uninit_tgt k ∗ FMR)) :=
              msim_frame_entails_bupd fmrL iprop(uninit_tgt k ∗ FMR) Hleft
            have UPDctx : (Own fmrc' : iProp «Σ») ⊢ iprop(|==> (Own fmrL ∗ CTX)) :=
              msim_frame_split_ctx fmrc' fmrL fmrR CTX Hsplit Hctx
            exact K fmrL WFL NEWorig fmrc' UPDctx
        | msim_assume_src MSIM_ASSUME_SRC ps0 pt0 fmr1 iP k_src i_tgt FMR CUR K =>
            apply _msim'.msim_assume_src MSIM_ASSUME_SRC ps0 pt0 fmrc0 iP
              k_src sti_tgt0 iprop(FMR ∗ CTX)
              (msim_frame_cur fmr1 fmrc0 CTX FMR UPD2 CUR)
            intro fmrc' VALID NEW
            have NEWassoc :
                (Own fmrc' : iProp «Σ») ⊢ iprop(|==> ((iP ∗ FMR) ∗ CTX)) :=
              msim_frame_assoc_bupd fmrc' iP FMR CTX NEW
            rcases Own_bupd_split NEWassoc VALID with
              ⟨fmrL, fmrR, Hsplit, Hleft, Hctx, Hvalid⟩
            have WFL : ✓ fmrL := Discrete.CMRA.valid_op_left Hvalid
            have NEWorig : (Own fmrL : iProp «Σ») ⊢ iprop(|==> (iP ∗ FMR)) :=
              msim_frame_entails_bupd fmrL iprop(iP ∗ FMR) Hleft
            have UPDctx : (Own fmrc' : iProp «Σ») ⊢ iprop(|==> (Own fmrL ∗ CTX)) :=
              msim_frame_split_ctx fmrc' fmrL fmrR CTX Hsplit Hctx
            exact K fmrL WFL NEWorig fmrc' UPDctx
        | msim_assume_tgt MSIM_ASSUME_TGT ps0 pt0 fmr1 iP i_src k_tgt FMR CUR K =>
            apply _msim'.msim_assume_tgt MSIM_ASSUME_TGT ps0 pt0 fmrc0 iP
              sti_src0 k_tgt iprop(FMR ∗ CTX)
              (msim_frame_cur_sep fmr1 fmrc0 CTX iP FMR UPD2 CUR)
            intro fmrc' VALID NEW
            rcases Own_bupd_split NEW VALID with
              ⟨fmrL, fmrR, Hsplit, Hleft, Hctx, Hvalid⟩
            have WFL : ✓ fmrL := Discrete.CMRA.valid_op_left Hvalid
            have NEWorig : (Own fmrL : iProp «Σ») ⊢ iprop(|==> FMR) :=
              msim_frame_entails_bupd fmrL FMR Hleft
            have UPDctx : (Own fmrc' : iProp «Σ») ⊢ iprop(|==> (Own fmrL ∗ CTX)) :=
              msim_frame_split_ctx fmrc' fmrL fmrR CTX Hsplit Hctx
            exact K fmrL WFL NEWorig fmrc' UPDctx
        | msim_assume_res_src MSIM_ASSUME_RES_SRC ps0 pt0 fmr1 r0 k_src i_tgt FMR CUR K =>
            apply _msim'.msim_assume_res_src MSIM_ASSUME_RES_SRC ps0 pt0 fmrc0
              r0 k_src sti_tgt0 iprop(FMR ∗ CTX)
              (msim_frame_cur fmr1 fmrc0 CTX FMR UPD2 CUR)
            intro fmrc' VALID NEW
            have NEWassoc :
                (Own fmrc' : iProp «Σ») ⊢ iprop(|==> ((Own r0 ∗ FMR) ∗ CTX)) :=
              msim_frame_assoc_bupd fmrc' (Own r0) FMR CTX NEW
            rcases Own_bupd_split NEWassoc VALID with
              ⟨fmrL, fmrR, Hsplit, Hleft, Hctx, Hvalid⟩
            have WFL : ✓ fmrL := Discrete.CMRA.valid_op_left Hvalid
            have NEWorig :
                (Own fmrL : iProp «Σ») ⊢ iprop(|==> (Own r0 ∗ FMR)) :=
              msim_frame_entails_bupd fmrL iprop(Own r0 ∗ FMR) Hleft
            have UPDctx : (Own fmrc' : iProp «Σ») ⊢ iprop(|==> (Own fmrL ∗ CTX)) :=
              msim_frame_split_ctx fmrc' fmrL fmrR CTX Hsplit Hctx
            exact K fmrL WFL NEWorig fmrc' UPDctx
        | msim_assume_res_tgt MSIM_ASSUME_PRECISE_TGT ps0 pt0 fmr1 r0 i_src k_tgt FMR CUR K =>
            apply _msim'.msim_assume_res_tgt MSIM_ASSUME_PRECISE_TGT ps0 pt0 fmrc0
              r0 sti_src0 k_tgt iprop(FMR ∗ CTX)
              (msim_frame_cur_sep fmr1 fmrc0 CTX (Own r0) FMR UPD2 CUR)
            intro fmrc' VALID NEW
            rcases Own_bupd_split NEW VALID with
              ⟨fmrL, fmrR, Hsplit, Hleft, Hctx, Hvalid⟩
            have WFL : ✓ fmrL := Discrete.CMRA.valid_op_left Hvalid
            have NEWorig : (Own fmrL : iProp «Σ») ⊢ iprop(|==> FMR) :=
              msim_frame_entails_bupd fmrL FMR Hleft
            have UPDctx : (Own fmrc' : iProp «Σ») ⊢ iprop(|==> (Own fmrL ∗ CTX)) :=
              msim_frame_split_ctx fmrc' fmrL fmrR CTX Hsplit Hctx
            exact K fmrL WFL NEWorig fmrc' UPDctx
        | msim_guarantee_src MSIM_GUARANTEE_SRC ps0 pt0 fmr1 iP k_src i_tgt FMR CUR K =>
            apply _msim'.msim_guarantee_src MSIM_GUARANTEE_SRC ps0 pt0 fmrc0
              iP k_src sti_tgt0 iprop(FMR ∗ CTX)
              (msim_frame_cur_sep fmr1 fmrc0 CTX iP FMR UPD2 CUR)
            intro fmrc' VALID NEW
            rcases Own_bupd_split NEW VALID with
              ⟨fmrL, fmrR, Hsplit, Hleft, Hctx, Hvalid⟩
            have WFL : ✓ fmrL := Discrete.CMRA.valid_op_left Hvalid
            have NEWorig : (Own fmrL : iProp «Σ») ⊢ iprop(|==> FMR) :=
              msim_frame_entails_bupd fmrL FMR Hleft
            have UPDctx : (Own fmrc' : iProp «Σ») ⊢ iprop(|==> (Own fmrL ∗ CTX)) :=
              msim_frame_split_ctx fmrc' fmrL fmrR CTX Hsplit Hctx
            exact K fmrL WFL NEWorig fmrc' UPDctx
        | msim_guarantee_tgt MSIM_GUARANTEE_TGT ps0 pt0 fmr1 iP i_src k_tgt FMR CUR K =>
            apply _msim'.msim_guarantee_tgt MSIM_GUARANTEE_TGT ps0 pt0 fmrc0
              iP sti_src0 k_tgt iprop(FMR ∗ CTX)
              (msim_frame_cur fmr1 fmrc0 CTX FMR UPD2 CUR)
            intro fmrc' VALID NEW
            have NEWassoc :
                (Own fmrc' : iProp «Σ») ⊢ iprop(|==> ((iP ∗ FMR) ∗ CTX)) :=
              msim_frame_assoc_bupd fmrc' iP FMR CTX NEW
            rcases Own_bupd_split NEWassoc VALID with
              ⟨fmrL, fmrR, Hsplit, Hleft, Hctx, Hvalid⟩
            have WFL : ✓ fmrL := Discrete.CMRA.valid_op_left Hvalid
            have NEWorig : (Own fmrL : iProp «Σ») ⊢ iprop(|==> (iP ∗ FMR)) :=
              msim_frame_entails_bupd fmrL iprop(iP ∗ FMR) Hleft
            have UPDctx : (Own fmrc' : iProp «Σ») ⊢ iprop(|==> (Own fmrL ∗ CTX)) :=
              msim_frame_split_ctx fmrc' fmrL fmrR CTX Hsplit Hctx
            exact K fmrL WFL NEWorig fmrc' UPDctx
        | msim_spawn MSIM_SPAWN ps0 pt0 fmr1 fn arg k_src k_tgt K =>
            apply _msim'.msim_spawn MSIM_SPAWN ps0 pt0 fmrc0 fn arg k_src k_tgt
            intro tid
            exact K tid fmrc0 UPD2
        | msim_yield MSIM_YIELD ps0 pt0 fmr1 tid k_src k_tgt FR INV K =>
            apply _msim'.msim_yield MSIM_YIELD ps0 pt0 fmrc0 tid k_src k_tgt
              iprop(FR ∗ CTX)
              (msim_frame_inv fmr1 fmrc0 CTX Ist FR UPD2 INV)
            intro fmrc' VALID INV'
            have INVassoc :
                (Own fmrc' : iProp «Σ») ⊢ iprop(|==> ((Ist ∗ FR) ∗ CTX)) :=
              msim_frame_assoc_bupd fmrc' Ist FR CTX INV'
            rcases Own_bupd_split INVassoc VALID with
              ⟨fmrL, fmrR, Hsplit, Hleft, Hctx, Hvalid⟩
            have WFL : ✓ fmrL := Discrete.CMRA.valid_op_left Hvalid
            have INVorig : (Own fmrL : iProp «Σ») ⊢ iprop(|==> (Ist ∗ FR)) :=
              msim_frame_entails_bupd fmrL iprop(Ist ∗ FR) Hleft
            have UPDctx : (Own fmrc' : iProp «Σ») ⊢ iprop(|==> (Own fmrL ∗ CTX)) :=
              msim_frame_split_ctx fmrc' fmrL fmrR CTX Hsplit Hctx
            exact K fmrL WFL INVorig fmrc' UPDctx
        | msim_gettid MSIM_GETTID ps0 pt0 fmr1 k_src k_tgt K =>
            apply _msim'.msim_gettid MSIM_GETTID ps0 pt0 fmrc0 k_src k_tgt
            intro tid
            exact K tid fmrc0 UPD2
        | msim_call_none MSIM_CALL_NONE ps0 pt0 fmr1 fn varg k_src i_tgt CLOSED FUN =>
            exact _msim'.msim_call_none MSIM_CALL_NONE ps0 pt0 fmrc0 fn varg
              k_src sti_tgt0 CLOSED FUN
        | msim_spawn_none MSIM_SPAWN_NONE ps0 pt0 fmr1 fn varg k_src i_tgt CLOSED FUN =>
            exact _msim'.msim_spawn_none MSIM_SPAWN_NONE ps0 pt0 fmrc0 fn varg
              k_src sti_tgt0 CLOSED FUN
        | msim_progress MSIM_PROGRESS sti_src sti_tgt fmr1 SIM0 =>
            exact _msim'.msim_progress MSIM_PROGRESS sti_src0 sti_tgt0 fmrc0
              (msim_frameC.msim_frameC_intro RR false false sti_src0 sti_tgt0
                fmr1 fmrc0 CTX SIM0 UPD2)

@[rocq_alias msim_frameC_spec]
theorem msim_frameC_spec :
    (msim_frameC («Σ» := «Σ»)) <9=
    gupaco8 (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist))
      (cpn8 (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist))) :=
  msim_compatible_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist)
    (msim_frameC («Σ» := «Σ»))
    (msim_frameC_compatible (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist))

@[rocq_alias msim_nodupC]
inductive msim_nodupC
    (r : msim_rel.{g,rs,rt} «Σ») :
    msim_rel.{g,rs,rt} «Σ» where
  | msim_nodupC_intro
      {Rs : Type rs} {Rt : Type rt}
      (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
      (ps pt : Bool)
      (sti_src : itree (crisE.{g} «Σ») Rs)
      (sti_tgt : itree (crisE.{g} «Σ») Rt)
      (fmr : GRAUR «Σ»)
      (SIM : ∀
        (NODFS : FinMap.map_Forall
          (fun _ (v : Option (fbody.{g} «Σ»)) =>
            v.isSome = true) fl_src)
        (NODFT : FinMap.map_Forall
          (fun _ (v : Option (fbody.{g} «Σ»)) =>
            v.isSome = true) fl_tgt),
        r Rs Rt RR ps pt sti_src sti_tgt fmr) :
      msim_nodupC r Rs Rt RR ps pt sti_src sti_tgt fmr

@[rocq_alias msim_nodupC_mon, paco]
theorem msim_nodupC_mon
    (r1 r2 : msim_rel.{g,rs,rt} «Σ»)
    (LE : r1 <8= r2) :
    (msim_nodupC («Σ» := «Σ») fl_src fl_tgt r1) <8=
    (msim_nodupC («Σ» := «Σ») fl_src fl_tgt r2) := by
  intro Rs Rt RR ps pt sti_src sti_tgt fmr PR
  cases PR with
  | msim_nodupC_intro RR ps pt sti_src sti_tgt fmr SIM =>
      exact msim_nodupC.msim_nodupC_intro RR ps pt sti_src sti_tgt fmr
        (fun NODFS NODFT =>
          LE Rs Rt RR ps pt sti_src sti_tgt fmr (SIM NODFS NODFT))

@[rocq_alias msim_nodupC_compatible]
theorem msim_nodupC_compatible :
    compatible8
      (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist))
      (msim_nodupC («Σ» := «Σ») fl_src fl_tgt) := by
  refine ⟨?_, ?_⟩
  · intro Rs Rt RR ps pt sti_src sti_tgt fmr r1 r2 PR LE
    exact msim_nodupC_mon (fl_src := fl_src) (fl_tgt := fl_tgt) r1 r2 LE
      Rs Rt RR ps pt sti_src sti_tgt fmr PR
  · intro r Rs Rt RR ps pt sti_src sti_tgt fmr PR
    cases PR with
    | msim_nodupC_intro RR ps pt sti_src sti_tgt fmr SIM =>
        let clo := msim_nodupC («Σ» := «Σ») fl_src fl_tgt
        have base_le : r <8= clo r := by
          intro Rs Rt RR ps pt sti_src sti_tgt fmr hr
          exact msim_nodupC.msim_nodupC_intro RR ps pt sti_src sti_tgt fmr
            (fun _ _ => hr)
        apply _msim_intro_hsupd (ctx := ctx) (fl_src := fl_src)
          (fl_tgt := fl_tgt) (Ist := Ist) (clo r) RR
        intro NODFS NODFT
        cases SIM NODFS NODFT with
        | msim_intro fmr0 IN UPD =>
            intro WF
            refine ⟨fmr0 NODFS NODFT WF, ?_, UPD NODFS NODFT WF⟩
            exact _msim'_mon (ctx := ctx) (fl_src := fl_src)
              (fl_tgt := fl_tgt) (Ist := Ist) r (clo r) RR
              (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
                (Ist := Ist) r RR)
              (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
                (Ist := Ist) (clo r) RR)
              base_le
              (fun ps pt sti_src sti_tgt fmr h =>
                _msim_mon_auto (ctx := ctx) (fl_src := fl_src)
                  (fl_tgt := fl_tgt) (Ist := Ist) r (clo r) RR ps pt
                  sti_src sti_tgt fmr h base_le)
              ps pt sti_src sti_tgt (fmr0 NODFS NODFT WF)
              (IN NODFS NODFT WF)

@[rocq_alias msim_nodupC_spec]
theorem msim_nodupC_spec :
    (msim_nodupC («Σ» := «Σ») fl_src fl_tgt) <9=
    gupaco8 (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist))
      (cpn8 (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist))) :=
  msim_compatible_spec (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
    (Ist := Ist)
    (msim_nodupC («Σ» := «Σ») fl_src fl_tgt)
    (msim_nodupC_compatible (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist))

private theorem _msim_update_of_bupd
    (r : msim_rel.{g,rs,rt} «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (ps pt : Bool)
    (sti_src : itree (crisE.{g} «Σ») Rs)
    (sti_tgt : itree (crisE.{g} «Σ») Rt)
    (fmr fmr' : GRAUR «Σ»)
    (SIM : _msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
      r RR ps pt sti_src sti_tgt fmr')
    (UPD : (Own fmr : iProp «Σ») ⊢ iprop(|==> Own fmr')) :
    _msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
      r RR ps pt sti_src sti_tgt fmr := by
  cases SIM with
  | msim_intro fmr0 IN UPD0 =>
      apply _msim_intro_hsupd (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist) r RR
      intro NODFS NODFT
      apply hsupd_update
      · intro WF
        exact ⟨fmr0 NODFS NODFT WF, IN NODFS NODFT WF,
          UPD0 NODFS NODFT WF⟩
      · exact Own_bupd_update UPD

@[rocq_alias msim_bindC]
inductive msim_bindC
    (r : msim_rel.{g,rs,rt} «Σ») :
    msim_rel.{g,rs,rt} «Σ» where
  | msim_bindC_intro
      {Qs : Type rs} {Qt : Type rt}
      (QQ : retr_type.{g,rs,rt} «Σ» Qs Qt)
      (ps pt : Bool)
      (i_src : itree (crisE.{g} «Σ») Qs)
      (i_tgt : itree (crisE.{g} «Σ») Qt)
      (fmr : GRAUR «Σ»)
      {Rs : Type rs} {Rt : Type rt}
      (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
      (k_src : Qs -> itree (crisE.{g} «Σ») Rs)
      (k_tgt : Qt -> itree (crisE.{g} «Σ») Rt)
      (SIM : r Qs Qt QQ ps pt i_src i_tgt fmr)
      (SIMK : ∀ vret_src vret_tgt fmr0,
        ((Own fmr0 : iProp «Σ») ⊢ iprop(|==> QQ vret_src vret_tgt)) ->
          r Rs Rt RR false false (k_src vret_src) (k_tgt vret_tgt) fmr0) :
      msim_bindC r Rs Rt RR ps pt
        (vret_src <- i_src ;; k_src vret_src)
        (vret_tgt <- i_tgt ;; k_tgt vret_tgt) fmr

@[rocq_alias msim_bindC_mon, paco]
theorem msim_bindC_mon
    (r1 r2 : msim_rel.{g,rs,rt} «Σ»)
    (LE : r1 <8= r2) :
    msim_bindC («Σ» := «Σ») r1 <8= msim_bindC («Σ» := «Σ») r2 := by
  intro Rs Rt RR ps pt sti_src sti_tgt fmr PR
  cases PR with
  | msim_bindC_intro QQ ps pt i_src i_tgt fmr RR k_src k_tgt SIM SIMK =>
      apply msim_bindC.msim_bindC_intro (QQ := QQ) (RR := RR)
      · exact LE _ _ _ _ _ _ _ _ SIM
      · intro vret_src vret_tgt fmr0 «RET»
        exact LE _ _ _ _ _ _ _ _ (SIMK vret_src vret_tgt fmr0 «RET»)

@[rocq_alias msim_bindC_wrespectful]
theorem msim_bindC_wrespectful :
    wrespectful8
      (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist))
      (msim_bindC («Σ» := «Σ»)) := by
  let gf :=
    _msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
  let clo := msim_bindC («Σ» := «Σ»)
  refine ⟨?_, ?_⟩
  · intro Rs Rt RR ps pt sti_src sti_tgt fmr r1 r2 PR LE
    exact msim_bindC_mon r1 r2 LE Rs Rt RR ps pt sti_src sti_tgt fmr PR
  · intro l r LER GF Rs Rt RR ps pt sti_src sti_tgt fmr PR
    cases PR with
    | msim_bindC_intro QQ ps pt i_src i_tgt fmr RR k_src k_tgt SIM SIMK =>
        rename_i Qs Qt
        have base_le : r <8= rclo8 clo r := by
          intro Rs Rt RR ps pt sti_src sti_tgt fmr hr
          exact rclo8.base hr
        have lift_l : l <8= (fun Rs Rt RR ps pt sti_src sti_tgt fmr =>
            gf (rclo8 clo r) RR ps pt sti_src sti_tgt fmr) := by
          intro Rs Rt RR ps pt sti_src sti_tgt fmr hl
          exact _msim_mon (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
            (Ist := Ist) Rs Rt RR ps pt sti_src sti_tgt fmr r (rclo8 clo r)
            (GF Rs Rt RR ps pt sti_src sti_tgt fmr hl) base_le
        let P : msim_type «Σ» Qs Qt :=
          fun ps pt src tgt fmr =>
            gf (rclo8 clo r) RR ps pt
              (vret_src <- src ;; k_src vret_src)
              (vret_tgt <- tgt ;; k_tgt vret_tgt) fmr
        have sim_gf : gf r QQ ps pt i_src i_tgt fmr :=
          GF _ _ QQ ps pt i_src i_tgt fmr SIM
        refine _msim_tarski (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) r QQ P ?_ ps pt i_src i_tgt fmr sim_gf
        intro ps0 pt0 src0 tgt0 fmr0 IN
        dsimp [P]
        apply _msim_intro_hsupd (ctx := ctx) (fl_src := fl_src)
          (fl_tgt := fl_tgt) (Ist := Ist) (rclo8 clo r) RR
        intro NODFS NODFT WF
        rcases IN NODFS NODFT WF with ⟨fmr1, STEP, UPD⟩
        cases STEP with
        | msim_ret MSIM_RET ps0 pt0 fmr1 v_src v_tgt «RET» =>
            simp only [bind_ret_l, itreeS.bind_ret_l] at *
            have simk_l := SIMK v_src v_tgt fmr1 «RET»
            have simk_gf :=
              lift_l _ _ RR false false (k_src v_src) (k_tgt v_tgt) fmr1 simk_l
            have simk_flag :=
              _msim_flag_mon (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
                (Ist := Ist) (rclo8 clo r) RR false false ps0 pt0
                (k_src v_src) (k_tgt v_tgt) fmr1 simk_gf
                (by intro h; cases h) (by intro h; cases h)
            cases simk_flag with
            | msim_intro fmr2 IN2 UPD2 =>
                exact hsupd_update
                  (_msim' (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
                    (Ist := Ist) (rclo8 clo r) RR
                    (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
                      (Ist := Ist) (rclo8 clo r) RR) ps0 pt0
                    (k_src v_src) (k_tgt v_tgt))
                  fmr1 fmr0 (by
                  intro WF1
                  exact ⟨fmr2 NODFS NODFT WF1, IN2 NODFS NODFT WF1,
                    UPD2 NODFS NODFT WF1⟩) (Own_bupd_update UPD) WF
        | msim_call MSIM_CALL ps0 pt0 fmr1 fn varg k_src0 k_tgt0 FR INV K =>
            simp only [msim_call_src, msim_call_tgt, bind_bind]
            refine ⟨fmr1, ?_, UPD⟩
            apply _msim'.msim_call MSIM_CALL ps0 pt0 fmr1 fn varg
              (fun vret => ret <- k_src0 vret ;; k_src ret)
              (fun vret => ret <- k_tgt0 vret ;; k_tgt ret) FR INV
            intro vret fmr2 VALID INV0
            exact K vret fmr2 VALID INV0
        | msim_io MSIM_IO ps0 pt0 fmr1 I O fn varg k_src0 k_tgt0 K =>
            simp only [msim_io_src, msim_io_tgt, bind_bind]
            refine ⟨fmr1, ?_, UPD⟩
            apply _msim'.msim_io MSIM_IO ps0 pt0 fmr1 I O fn varg
              (fun vret => ret <- k_src0 vret ;; k_src ret)
              (fun vret => ret <- k_tgt0 vret ;; k_tgt ret)
            intro vret
            exact K vret
        | msim_inline_src MSIM_INLINE_SRC ps0 pt0 fmr1 fn f varg k_src0 i_tgt0 FUN K =>
            simp only [msim_call_src, bind_bind]
            refine ⟨fmr1, ?_, UPD⟩
            apply _msim'.msim_inline_src MSIM_INLINE_SRC ps0 pt0 fmr1 fn f
              varg (fun vret => ret <- k_src0 vret ;; k_src ret)
              (ret <- tgt0 ;; k_tgt ret) FUN
            dsimp [P] at K
            simpa only [bind_bind, bind_tau] using K
        | msim_inline_tgt MSIM_INLINE_TGT ps0 pt0 fmr1 fn f varg i_src0 k_tgt0 FUN K =>
            simp only [msim_call_tgt, bind_bind]
            refine ⟨fmr1, ?_, UPD⟩
            apply _msim'.msim_inline_tgt MSIM_INLINE_TGT ps0 pt0 fmr1 fn f
              varg (ret <- src0 ;; k_src ret)
              (fun vret => ret <- k_tgt0 vret ;; k_tgt ret) FUN
            dsimp [P] at K
            simpa only [bind_bind, bind_tau] using K
        | msim_tau_src MSIM_TAU_SRC ps0 pt0 fmr1 i_src1 i_tgt1 K =>
            rw [bind_tau]
            refine ⟨fmr1, ?_, UPD⟩
            exact _msim'.msim_tau_src MSIM_TAU_SRC ps0 pt0 fmr1
              (ret <- i_src1 ;; k_src ret) (ret <- tgt0 ;; k_tgt ret) K
        | msim_tau_tgt MSIM_TAU_TGT ps0 pt0 fmr1 i_src1 i_tgt1 K =>
            rw [bind_tau]
            refine ⟨fmr1, ?_, UPD⟩
            exact _msim'.msim_tau_tgt MSIM_TAU_TGT ps0 pt0 fmr1
              (ret <- src0 ;; k_src ret) (ret <- i_tgt1 ;; k_tgt ret) K
        | msim_choose_src MSIM_CHOOSE_SRC ps0 pt0 fmr1 X x k_src0 i_tgt0 K =>
            simp only [msim_choose_src, bind_bind]
            refine ⟨fmr1, ?_, UPD⟩
            exact _msim'.msim_choose_src MSIM_CHOOSE_SRC ps0 pt0 fmr1 X x
              (fun x => ret <- k_src0 x ;; k_src ret)
              (ret <- tgt0 ;; k_tgt ret) K
        | msim_choose_tgt MSIM_CHOOSE_TGT ps0 pt0 fmr1 X i_src0 k_tgt0 K =>
            simp only [msim_choose_tgt, bind_bind]
            refine ⟨fmr1, ?_, UPD⟩
            apply _msim'.msim_choose_tgt MSIM_CHOOSE_TGT ps0 pt0 fmr1 X
              (ret <- src0 ;; k_src ret)
              (fun x => ret <- k_tgt0 x ;; k_tgt ret)
            intro x
            exact K x
        | msim_take_src MSIM_TAKE_SRC ps0 pt0 fmr1 X k_src0 i_tgt0 K =>
            simp only [msim_take_src, bind_bind]
            refine ⟨fmr1, ?_, UPD⟩
            apply _msim'.msim_take_src MSIM_TAKE_SRC ps0 pt0 fmr1 X
              (fun x => ret <- k_src0 x ;; k_src ret)
              (ret <- tgt0 ;; k_tgt ret)
            intro x
            exact K x
        | msim_take_tgt MSIM_TAKE_TGT ps0 pt0 fmr1 X x i_src0 k_tgt0 K =>
            simp only [msim_take_tgt, bind_bind]
            refine ⟨fmr1, ?_, UPD⟩
            exact _msim'.msim_take_tgt MSIM_TAKE_TGT ps0 pt0 fmr1 X x
              (ret <- src0 ;; k_src ret)
              (fun x => ret <- k_tgt0 x ;; k_tgt ret) K
        | msim_sput_src MSIM_SPUT_SRC ps0 pt0 fmr1 FMR k_src0 i_tgt0 k v v' CUR K =>
            simp only [msim_sput_src, bind_bind]
            refine ⟨fmr1, ?_, UPD⟩
            apply _msim'.msim_sput_src MSIM_SPUT_SRC ps0 pt0 fmr1 FMR
              (fun u => ret <- k_src0 u ;; k_src ret)
              (ret <- tgt0 ;; k_tgt ret) k v v' CUR
            intro fmr2 VALID NEW
            exact K fmr2 VALID NEW
        | msim_sput_tgt MSIM_SPUT_TGT ps0 pt0 fmr1 FMR i_src0 k_tgt0 k v v' CUR K =>
            simp only [msim_sput_tgt, bind_bind]
            refine ⟨fmr1, ?_, UPD⟩
            apply _msim'.msim_sput_tgt MSIM_SPUT_TGT ps0 pt0 fmr1 FMR
              (ret <- src0 ;; k_src ret)
              (fun u => ret <- k_tgt0 u ;; k_tgt ret) k v v' CUR
            intro fmr2 VALID NEW
            exact K fmr2 VALID NEW
        | msim_sget_src MSIM_SGET_SRC ps0 pt0 fmr1 FMR k_src0 i_tgt0 k v CUR K =>
            simp only [msim_sget_src, bind_bind]
            refine ⟨fmr1, ?_, UPD⟩
            apply _msim'.msim_sget_src MSIM_SGET_SRC ps0 pt0 fmr1 FMR
              (fun v => ret <- k_src0 v ;; k_src ret)
              (ret <- tgt0 ;; k_tgt ret) k v CUR
            intro fmr2 VALID NEW
            exact K fmr2 VALID NEW
        | msim_sget_tgt MSIM_SGET_TGT ps0 pt0 fmr1 FMR i_src0 k_tgt0 k v CUR K =>
            simp only [msim_sget_tgt, bind_bind]
            refine ⟨fmr1, ?_, UPD⟩
            apply _msim'.msim_sget_tgt MSIM_SGET_TGT ps0 pt0 fmr1 FMR
              (ret <- src0 ;; k_src ret)
              (fun v => ret <- k_tgt0 v ;; k_tgt ret) k v CUR
            intro fmr2 VALID NEW
            exact K fmr2 VALID NEW
        | msim_sput_src_uninit MSIM_SPUT_SRC_UNINIT ps0 pt0 fmr1 FMR k_src0 i_tgt0 k v' CUR K =>
            simp only [msim_sput_src, bind_bind]
            refine ⟨fmr1, ?_, UPD⟩
            apply _msim'.msim_sput_src_uninit MSIM_SPUT_SRC_UNINIT ps0 pt0 fmr1 FMR
              (fun u => ret <- k_src0 u ;; k_src ret)
              (ret <- tgt0 ;; k_tgt ret) k v' CUR
            intro fmr2 VALID NEW
            exact K fmr2 VALID NEW
        | msim_sput_tgt_uninit MSIM_SPUT_TGT_UNINIT ps0 pt0 fmr1 FMR i_src0 k_tgt0 k v' CUR K =>
            simp only [msim_sput_tgt, bind_bind]
            refine ⟨fmr1, ?_, UPD⟩
            apply _msim'.msim_sput_tgt_uninit MSIM_SPUT_TGT_UNINIT ps0 pt0 fmr1 FMR
              (ret <- src0 ;; k_src ret)
              (fun u => ret <- k_tgt0 u ;; k_tgt ret) k v' CUR
            intro fmr2 VALID NEW
            exact K fmr2 VALID NEW
        | msim_sget_src_uninit MSIM_SGET_SRC_UNINIT ps0 pt0 fmr1 FMR k_src0 i_tgt0 k CUR K =>
            simp only [msim_sget_src, bind_bind]
            refine ⟨fmr1, ?_, UPD⟩
            apply _msim'.msim_sget_src_uninit MSIM_SGET_SRC_UNINIT ps0 pt0 fmr1 FMR
              (fun v => ret <- k_src0 v ;; k_src ret)
              (ret <- tgt0 ;; k_tgt ret) k CUR
            intro fmr2 VALID NEW
            exact K fmr2 VALID NEW
        | msim_sget_tgt_uninit MSIM_SGET_TGT_UNINIT ps0 pt0 fmr1 FMR i_src0 k_tgt0 k CUR K =>
            simp only [msim_sget_tgt, bind_bind]
            refine ⟨fmr1, ?_, UPD⟩
            apply _msim'.msim_sget_tgt_uninit MSIM_SGET_TGT_UNINIT ps0 pt0 fmr1 FMR
              (ret <- src0 ;; k_src ret)
              (fun v => ret <- k_tgt0 v ;; k_tgt ret) k CUR
            intro fmr2 VALID NEW
            exact K fmr2 VALID NEW
        | msim_assume_src MSIM_ASSUME_SRC ps0 pt0 fmr1 iP k_src0 i_tgt0 FMR CUR K =>
            simp only [msim_assume_src, bind_bind]
            refine ⟨fmr1, ?_, UPD⟩
            apply _msim'.msim_assume_src MSIM_ASSUME_SRC ps0 pt0 fmr1 iP
              (fun u => ret <- k_src0 u ;; k_src ret)
              (ret <- tgt0 ;; k_tgt ret) FMR CUR
            intro fmr2 VALID NEW
            exact K fmr2 VALID NEW
        | msim_assume_tgt MSIM_ASSUME_TGT ps0 pt0 fmr1 iP i_src0 k_tgt0 FMR CUR K =>
            simp only [msim_assume_tgt, bind_bind]
            refine ⟨fmr1, ?_, UPD⟩
            apply _msim'.msim_assume_tgt MSIM_ASSUME_TGT ps0 pt0 fmr1 iP
              (ret <- src0 ;; k_src ret)
              (fun u => ret <- k_tgt0 u ;; k_tgt ret) FMR CUR
            intro fmr2 VALID NEW
            exact K fmr2 VALID NEW
        | msim_assume_res_src MSIM_ASSUME_RES_SRC ps0 pt0 fmr1 r0 k_src0 i_tgt0 FMR CUR K =>
            simp only [msim_assume_res_src, bind_bind]
            refine ⟨fmr1, ?_, UPD⟩
            apply _msim'.msim_assume_res_src MSIM_ASSUME_RES_SRC ps0 pt0 fmr1 r0
              (fun u => ret <- k_src0 u ;; k_src ret)
              (ret <- tgt0 ;; k_tgt ret) FMR CUR
            intro fmr2 VALID NEW
            exact K fmr2 VALID NEW
        | msim_assume_res_tgt MSIM_ASSUME_PRECISE_TGT ps0 pt0 fmr1 r0 i_src0 k_tgt0 FMR CUR K =>
            simp only [msim_assume_res_tgt, bind_bind]
            refine ⟨fmr1, ?_, UPD⟩
            apply _msim'.msim_assume_res_tgt MSIM_ASSUME_PRECISE_TGT ps0 pt0 fmr1 r0
              (ret <- src0 ;; k_src ret)
              (fun u => ret <- k_tgt0 u ;; k_tgt ret) FMR CUR
            intro fmr2 VALID NEW
            exact K fmr2 VALID NEW
        | msim_guarantee_src MSIM_GUARANTEE_SRC ps0 pt0 fmr1 iP k_src0 i_tgt0 FMR CUR K =>
            simp only [msim_guarantee_src, bind_bind]
            refine ⟨fmr1, ?_, UPD⟩
            apply _msim'.msim_guarantee_src MSIM_GUARANTEE_SRC ps0 pt0 fmr1 iP
              (fun u => ret <- k_src0 u ;; k_src ret)
              (ret <- tgt0 ;; k_tgt ret) FMR CUR
            intro fmr2 VALID NEW
            exact K fmr2 VALID NEW
        | msim_guarantee_tgt MSIM_GUARANTEE_TGT ps0 pt0 fmr1 iP i_src0 k_tgt0 FMR CUR K =>
            simp only [msim_guarantee_tgt, bind_bind]
            refine ⟨fmr1, ?_, UPD⟩
            apply _msim'.msim_guarantee_tgt MSIM_GUARANTEE_TGT ps0 pt0 fmr1 iP
              (ret <- src0 ;; k_src ret)
              (fun u => ret <- k_tgt0 u ;; k_tgt ret) FMR CUR
            intro fmr2 VALID NEW
            exact K fmr2 VALID NEW
        | msim_spawn MSIM_SPAWN ps0 pt0 fmr1 fn arg k_src0 k_tgt0 K =>
            simp only [msim_spawn_src, msim_spawn_tgt, bind_bind]
            refine ⟨fmr1, ?_, UPD⟩
            apply _msim'.msim_spawn MSIM_SPAWN ps0 pt0 fmr1 fn arg
              (fun tid => ret <- k_src0 tid ;; k_src ret)
              (fun tid => ret <- k_tgt0 tid ;; k_tgt ret)
            intro tid
            exact K tid
        | msim_yield MSIM_YIELD ps0 pt0 fmr1 tid k_src0 k_tgt0 FR INV K =>
            simp only [msim_yield_src, msim_yield_tgt, bind_bind]
            refine ⟨fmr1, ?_, UPD⟩
            apply _msim'.msim_yield MSIM_YIELD ps0 pt0 fmr1 tid
              (fun u => ret <- k_src0 u ;; k_src ret)
              (fun u => ret <- k_tgt0 u ;; k_tgt ret) FR INV
            intro fmr2 VALID INV0
            exact K fmr2 VALID INV0
        | msim_gettid MSIM_GETTID ps0 pt0 fmr1 k_src0 k_tgt0 K =>
            simp only [msim_gettid_src, msim_gettid_tgt, bind_bind]
            refine ⟨fmr1, ?_, UPD⟩
            apply _msim'.msim_gettid MSIM_GETTID ps0 pt0 fmr1
              (fun tid => ret <- k_src0 tid ;; k_src ret)
              (fun tid => ret <- k_tgt0 tid ;; k_tgt ret)
            intro tid
            exact K tid
        | msim_call_none MSIM_CALL_NONE ps0 pt0 fmr1 fn varg k_src0 i_tgt0 CLOSED FUN =>
            simp only [msim_call_src, bind_bind]
            refine ⟨fmr1, ?_, UPD⟩
            exact _msim'.msim_call_none MSIM_CALL_NONE ps0 pt0 fmr1 fn varg
              (fun vret => ret <- k_src0 vret ;; k_src ret)
              (ret <- tgt0 ;; k_tgt ret) CLOSED FUN
        | msim_spawn_none MSIM_SPAWN_NONE ps0 pt0 fmr1 fn varg k_src0 i_tgt0 CLOSED FUN =>
            simp only [msim_spawn_src, bind_bind]
            refine ⟨fmr1, ?_, UPD⟩
            exact _msim'.msim_spawn_none MSIM_SPAWN_NONE ps0 pt0 fmr1 fn varg
              (fun tid => ret <- k_src0 tid ;; k_src ret)
              (ret <- tgt0 ;; k_tgt ret) CLOSED FUN
        | msim_progress MSIM_PROGRESS src1 tgt1 fmr1 SIM0 =>
            refine ⟨fmr1, ?_, UPD⟩
            exact _msim'.msim_progress MSIM_PROGRESS
              (ret <- src0 ;; k_src ret) (ret <- tgt0 ;; k_tgt ret) fmr1
              (rclo8_clo_base clo r _ _ _ _ _ _ _ _
                (msim_bindC.msim_bindC_intro (QQ := QQ) (RR := RR)
                  (ps := false) (pt := false) (i_src := src0) (i_tgt := tgt0)
                  (fmr := fmr1) (k_src := k_src) (k_tgt := k_tgt) SIM0
                  (fun vret_src vret_tgt fmr2 «RET» =>
                    LER _ _ _ _ _ _ _ _ (SIMK vret_src vret_tgt fmr2 «RET»))))
@[rocq_alias msim_bindC_spec]
theorem msim_bindC_spec :
    (msim_bindC («Σ» := «Σ»)) <9=
    gupaco8 (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist))
      (cpn8 (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
        (Ist := Ist))) := by
  apply wrespect8_uclo
  · exact _msim_mon (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
  · exact msim_bindC_wrespectful (ctx := ctx) (fl_src := fl_src)
      (fl_tgt := fl_tgt) (Ist := Ist)

/- Lean fixes the source and target return universes of `msim_rel`, whereas
Rocq's universe-polymorphic relation can be instantiated at the intermediate
return types of a bind.  This bridge is the direct heterogeneous-universe
counterpart of `msim_bindC_spec`; it is used when those universes differ. -/
theorem msim_bind.{qs,qt}
    {Qs : Type qs} {Qt : Type qt}
    (QQ : retr_type.{g,qs,qt} «Σ» Qs Qt)
    (ps pt : Bool)
    (i_src : itree (crisE.{g} «Σ») Qs)
    (i_tgt : itree (crisE.{g} «Σ») Qt)
    (fmr : GRAUR «Σ»)
    {Rs : Type rs} {Rt : Type rt}
    (RR : retr_type.{g,rs,rt} «Σ» Rs Rt)
    (k_src : Qs → itree (crisE.{g} «Σ») Rs)
    (k_tgt : Qt → itree (crisE.{g} «Σ») Rt)
    (SIM : msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) QQ ps pt i_src i_tgt fmr)
    (SIMK : ∀ vret_src vret_tgt fmr0,
      ((Own fmr0 : iProp «Σ») ⊢ iprop(|==> QQ vret_src vret_tgt)) →
        msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist) RR false false (k_src vret_src) (k_tgt vret_tgt) fmr0) :
    msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) RR ps pt
      (vret_src <- i_src ;; k_src vret_src)
      (vret_tgt <- i_tgt ;; k_tgt vret_tgt) fmr := by
  classical
  let gfQ : msim_rel.{g,qs,qt} «Σ» → msim_rel.{g,qs,qt} «Σ» :=
    _msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
  let gfR : msim_rel.{g,rs,rt} «Σ» → msim_rel.{g,rs,rt} «Σ» :=
    _msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt) (Ist := Ist)
  let bind_src (src : itree (crisE.{g} «Σ») Qs) :
      itree (crisE.{g} «Σ») Rs :=
    vret_src <- src ;; k_src vret_src
  let bind_tgt (tgt : itree (crisE.{g} «Σ») Qt) :
      itree (crisE.{g} «Σ») Rt :=
    vret_tgt <- tgt ;; k_tgt vret_tgt
  let l : msim_rel.{g,rs,rt} «Σ» :=
    fun Rs0 Rt0 RR0 ps0 pt0 sti_src0 sti_tgt0 fmr0 =>
      ∃ hRs : Rs0 = Rs, ∃ hRt : Rt0 = Rt,
        HEq RR0 RR ∧
        ∃ src0 : itree (crisE.{g} «Σ») Qs,
        ∃ tgt0 : itree (crisE.{g} «Σ») Qt,
          HEq sti_src0 (bind_src src0) ∧
          HEq sti_tgt0 (bind_tgt tgt0) ∧
          paco8 gfQ Bot8 Qs Qt QQ ps0 pt0 src0 tgt0 fmr0
  refine paco8_acc gfR l Bot8 ?_ Rs Rt RR ps pt
    (bind_src i_src) (bind_tgt i_tgt) fmr ?_
  · intro rr _ CIH Rs0 Rt0 RR0 ps0 pt0 sti_src0 sti_tgt0 fmr0 Hseed
    rcases Hseed with
      ⟨hRs, hRt, hRR, src0, tgt0, hsrc, htgt, Hpaco⟩
    cases hRs
    cases hRt
    have hRR' : RR0 = RR := eq_of_heq hRR
    cases hRR'
    have hsrc' : sti_src0 = bind_src src0 := eq_of_heq hsrc
    cases hsrc'
    have htgt' : sti_tgt0 = bind_tgt tgt0 := eq_of_heq htgt
    cases htgt'
    have HstepQ :
        gfQ (upaco8 gfQ Bot8) Qs Qt QQ ps0 pt0 src0 tgt0 fmr0 :=
      paco8_unfold gfQ
        (_msim_mon (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
          (Ist := Ist))
        Bot8 Qs Qt QQ ps0 pt0 src0 tgt0 fmr0 Hpaco
    let P : msim_type.{g,qs,qt} «Σ» Qs Qt :=
      fun ps1 pt1 src1 tgt1 fmr1 =>
        gfR (upaco8 gfR rr) Rs Rt RR ps1 pt1
          (bind_src src1) (bind_tgt tgt1) fmr1
    apply paco8_fold
    refine _msim_tarski (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
      (Ist := Ist) (upaco8 gfQ Bot8) QQ P ?_
      ps0 pt0 src0 tgt0 fmr0 HstepQ
    intro ps1 pt1 src1 tgt1 fmr1 IN
    dsimp [P, bind_src, bind_tgt]
    apply _msim_intro_hsupd (ctx := ctx) (fl_src := fl_src)
      (fl_tgt := fl_tgt) (Ist := Ist) (upaco8 gfR rr) RR
    intro NODFS NODFT WF
    rcases IN NODFS NODFT WF with ⟨fmr2, STEP, UPD⟩
    cases STEP with
    | msim_ret MSIM_RET ps1 pt1 fmr2 v_src v_tgt «RET» =>
        simp only [bind_ret_l, itreeS.bind_ret_l] at *
        have SIMKpaco := SIMK v_src v_tgt fmr2 «RET»
        have SIMKstep :
            gfR (upaco8 gfR Bot8) Rs Rt RR false false
              (k_src v_src) (k_tgt v_tgt) fmr2 :=
          paco8_unfold gfR
            (_msim_mon (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
              (Ist := Ist))
            Bot8 Rs Rt RR false false (k_src v_src) (k_tgt v_tgt)
            fmr2 SIMKpaco
        have bot_le : Bot8 <8= rr := by
          intro Rs Rt RR ps pt sti_src sti_tgt fmr h
          cases h
        have le_upaco : upaco8 gfR Bot8 <8= upaco8 gfR rr := by
          intro Rs Rt RR ps pt sti_src sti_tgt fmr h
          exact upaco8_mon gfR Rs Rt RR ps pt sti_src sti_tgt fmr
            Bot8 rr h bot_le
        have SIMKstep' :
            gfR (upaco8 gfR rr) Rs Rt RR false false
              (k_src v_src) (k_tgt v_tgt) fmr2 :=
          _msim_mon (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
            (Ist := Ist) Rs Rt RR false false
            (k_src v_src) (k_tgt v_tgt) fmr2
            (upaco8 gfR Bot8) (upaco8 gfR rr) SIMKstep le_upaco
        have SIMKflag :=
          _msim_flag_mon (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
            (Ist := Ist) (upaco8 gfR rr) RR false false ps1 pt1
            (k_src v_src) (k_tgt v_tgt) fmr2 SIMKstep'
            (by intro h; cases h) (by intro h; cases h)
        cases SIMKflag with
        | msim_intro fmr3 IN3 UPD3 =>
            exact hsupd_update
              (_msim' (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
                (Ist := Ist) (upaco8 gfR rr) RR
                (_msim (ctx := ctx) (fl_src := fl_src) (fl_tgt := fl_tgt)
                  (Ist := Ist) (upaco8 gfR rr) RR) ps1 pt1
                (k_src v_src) (k_tgt v_tgt))
              fmr2 fmr1 (by
              intro WF2
              exact ⟨fmr3 NODFS NODFT WF2, IN3 NODFS NODFT WF2,
                UPD3 NODFS NODFT WF2⟩) (Own_bupd_update UPD) WF
    | msim_call MSIM_CALL ps1 pt1 fmr2 fn varg k_src0 k_tgt0 FR INV K =>
        simp only [msim_call_src, msim_call_tgt, bind_bind]
        refine ⟨fmr2, ?_, UPD⟩
        apply _msim'.msim_call MSIM_CALL ps1 pt1 fmr2 fn varg
          (fun vret => ret <- k_src0 vret ;; k_src ret)
          (fun vret => ret <- k_tgt0 vret ;; k_tgt ret) FR INV
        intro vret fmr3 VALID INV0
        exact K vret fmr3 VALID INV0
    | msim_io MSIM_IO ps1 pt1 fmr2 I O fn varg k_src0 k_tgt0 K =>
        simp only [msim_io_src, msim_io_tgt, bind_bind]
        refine ⟨fmr2, ?_, UPD⟩
        apply _msim'.msim_io MSIM_IO ps1 pt1 fmr2 I O fn varg
          (fun vret => ret <- k_src0 vret ;; k_src ret)
          (fun vret => ret <- k_tgt0 vret ;; k_tgt ret)
        intro vret
        exact K vret
    | msim_inline_src MSIM_INLINE_SRC ps1 pt1 fmr2 fn f varg k_src0 i_tgt0 FUN K =>
        simp only [msim_call_src, bind_bind]
        refine ⟨fmr2, ?_, UPD⟩
        apply _msim'.msim_inline_src MSIM_INLINE_SRC ps1 pt1 fmr2 fn f
          varg (fun vret => ret <- k_src0 vret ;; k_src ret)
          (ret <- tgt1 ;; k_tgt ret) FUN
        dsimp [P, bind_src, bind_tgt] at K
        simpa only [bind_bind, bind_tau] using K
    | msim_inline_tgt MSIM_INLINE_TGT ps1 pt1 fmr2 fn f varg i_src0 k_tgt0 FUN K =>
        simp only [msim_call_tgt, bind_bind]
        refine ⟨fmr2, ?_, UPD⟩
        apply _msim'.msim_inline_tgt MSIM_INLINE_TGT ps1 pt1 fmr2 fn f
          varg (ret <- src1 ;; k_src ret)
          (fun vret => ret <- k_tgt0 vret ;; k_tgt ret) FUN
        dsimp [P, bind_src, bind_tgt] at K
        simpa only [bind_bind, bind_tau] using K
    | msim_tau_src MSIM_TAU_SRC ps1 pt1 fmr2 i_src1 i_tgt1 K =>
        rw [bind_tau]
        refine ⟨fmr2, ?_, UPD⟩
        exact _msim'.msim_tau_src MSIM_TAU_SRC ps1 pt1 fmr2
          (ret <- i_src1 ;; k_src ret) (ret <- tgt1 ;; k_tgt ret) K
    | msim_tau_tgt MSIM_TAU_TGT ps1 pt1 fmr2 i_src1 i_tgt1 K =>
        rw [bind_tau]
        refine ⟨fmr2, ?_, UPD⟩
        exact _msim'.msim_tau_tgt MSIM_TAU_TGT ps1 pt1 fmr2
          (ret <- src1 ;; k_src ret) (ret <- i_tgt1 ;; k_tgt ret) K
    | msim_choose_src MSIM_CHOOSE_SRC ps1 pt1 fmr2 X x k_src0 i_tgt0 K =>
        simp only [msim_choose_src, bind_bind]
        refine ⟨fmr2, ?_, UPD⟩
        exact _msim'.msim_choose_src MSIM_CHOOSE_SRC ps1 pt1 fmr2 X x
          (fun x => ret <- k_src0 x ;; k_src ret)
          (ret <- tgt1 ;; k_tgt ret) K
    | msim_choose_tgt MSIM_CHOOSE_TGT ps1 pt1 fmr2 X i_src0 k_tgt0 K =>
        simp only [msim_choose_tgt, bind_bind]
        refine ⟨fmr2, ?_, UPD⟩
        apply _msim'.msim_choose_tgt MSIM_CHOOSE_TGT ps1 pt1 fmr2 X
          (ret <- src1 ;; k_src ret)
          (fun x => ret <- k_tgt0 x ;; k_tgt ret)
        intro x
        exact K x
    | msim_take_src MSIM_TAKE_SRC ps1 pt1 fmr2 X k_src0 i_tgt0 K =>
        simp only [msim_take_src, bind_bind]
        refine ⟨fmr2, ?_, UPD⟩
        apply _msim'.msim_take_src MSIM_TAKE_SRC ps1 pt1 fmr2 X
          (fun x => ret <- k_src0 x ;; k_src ret)
          (ret <- tgt1 ;; k_tgt ret)
        intro x
        exact K x
    | msim_take_tgt MSIM_TAKE_TGT ps1 pt1 fmr2 X x i_src0 k_tgt0 K =>
        simp only [msim_take_tgt, bind_bind]
        refine ⟨fmr2, ?_, UPD⟩
        exact _msim'.msim_take_tgt MSIM_TAKE_TGT ps1 pt1 fmr2 X x
          (ret <- src1 ;; k_src ret)
          (fun x => ret <- k_tgt0 x ;; k_tgt ret) K
    | msim_sput_src MSIM_SPUT_SRC ps1 pt1 fmr2 FMR k_src0 i_tgt0 k v v' CUR K =>
        simp only [msim_sput_src, bind_bind]
        refine ⟨fmr2, ?_, UPD⟩
        apply _msim'.msim_sput_src MSIM_SPUT_SRC ps1 pt1 fmr2 FMR
          (fun u => ret <- k_src0 u ;; k_src ret)
          (ret <- tgt1 ;; k_tgt ret) k v v' CUR
        intro fmr3 VALID NEW
        exact K fmr3 VALID NEW
    | msim_sput_tgt MSIM_SPUT_TGT ps1 pt1 fmr2 FMR i_src0 k_tgt0 k v v' CUR K =>
        simp only [msim_sput_tgt, bind_bind]
        refine ⟨fmr2, ?_, UPD⟩
        apply _msim'.msim_sput_tgt MSIM_SPUT_TGT ps1 pt1 fmr2 FMR
          (ret <- src1 ;; k_src ret)
          (fun u => ret <- k_tgt0 u ;; k_tgt ret) k v v' CUR
        intro fmr3 VALID NEW
        exact K fmr3 VALID NEW
    | msim_sget_src MSIM_SGET_SRC ps1 pt1 fmr2 FMR k_src0 i_tgt0 k v CUR K =>
        simp only [msim_sget_src, bind_bind]
        refine ⟨fmr2, ?_, UPD⟩
        apply _msim'.msim_sget_src MSIM_SGET_SRC ps1 pt1 fmr2 FMR
          (fun v => ret <- k_src0 v ;; k_src ret)
          (ret <- tgt1 ;; k_tgt ret) k v CUR
        intro fmr3 VALID NEW
        exact K fmr3 VALID NEW
    | msim_sget_tgt MSIM_SGET_TGT ps1 pt1 fmr2 FMR i_src0 k_tgt0 k v CUR K =>
        simp only [msim_sget_tgt, bind_bind]
        refine ⟨fmr2, ?_, UPD⟩
        apply _msim'.msim_sget_tgt MSIM_SGET_TGT ps1 pt1 fmr2 FMR
          (ret <- src1 ;; k_src ret)
          (fun v => ret <- k_tgt0 v ;; k_tgt ret) k v CUR
        intro fmr3 VALID NEW
        exact K fmr3 VALID NEW
    | msim_sput_src_uninit MSIM_SPUT_SRC_UNINIT ps1 pt1 fmr2 FMR k_src0 i_tgt0 k v' CUR K =>
        simp only [msim_sput_src, bind_bind]
        refine ⟨fmr2, ?_, UPD⟩
        apply _msim'.msim_sput_src_uninit MSIM_SPUT_SRC_UNINIT ps1 pt1 fmr2 FMR
          (fun u => ret <- k_src0 u ;; k_src ret)
          (ret <- tgt1 ;; k_tgt ret) k v' CUR
        intro fmr3 VALID NEW
        exact K fmr3 VALID NEW
    | msim_sput_tgt_uninit MSIM_SPUT_TGT_UNINIT ps1 pt1 fmr2 FMR i_src0 k_tgt0 k v' CUR K =>
        simp only [msim_sput_tgt, bind_bind]
        refine ⟨fmr2, ?_, UPD⟩
        apply _msim'.msim_sput_tgt_uninit MSIM_SPUT_TGT_UNINIT ps1 pt1 fmr2 FMR
          (ret <- src1 ;; k_src ret)
          (fun u => ret <- k_tgt0 u ;; k_tgt ret) k v' CUR
        intro fmr3 VALID NEW
        exact K fmr3 VALID NEW
    | msim_sget_src_uninit MSIM_SGET_SRC_UNINIT ps1 pt1 fmr2 FMR k_src0 i_tgt0 k CUR K =>
        simp only [msim_sget_src, bind_bind]
        refine ⟨fmr2, ?_, UPD⟩
        apply _msim'.msim_sget_src_uninit MSIM_SGET_SRC_UNINIT ps1 pt1 fmr2 FMR
          (fun v => ret <- k_src0 v ;; k_src ret)
          (ret <- tgt1 ;; k_tgt ret) k CUR
        intro fmr3 VALID NEW
        exact K fmr3 VALID NEW
    | msim_sget_tgt_uninit MSIM_SGET_TGT_UNINIT ps1 pt1 fmr2 FMR i_src0 k_tgt0 k CUR K =>
        simp only [msim_sget_tgt, bind_bind]
        refine ⟨fmr2, ?_, UPD⟩
        apply _msim'.msim_sget_tgt_uninit MSIM_SGET_TGT_UNINIT ps1 pt1 fmr2 FMR
          (ret <- src1 ;; k_src ret)
          (fun v => ret <- k_tgt0 v ;; k_tgt ret) k CUR
        intro fmr3 VALID NEW
        exact K fmr3 VALID NEW
    | msim_assume_src MSIM_ASSUME_SRC ps1 pt1 fmr2 iP k_src0 i_tgt0 FMR CUR K =>
        simp only [msim_assume_src, bind_bind]
        refine ⟨fmr2, ?_, UPD⟩
        apply _msim'.msim_assume_src MSIM_ASSUME_SRC ps1 pt1 fmr2 iP
          (fun u => ret <- k_src0 u ;; k_src ret)
          (ret <- tgt1 ;; k_tgt ret) FMR CUR
        intro fmr3 VALID NEW
        exact K fmr3 VALID NEW
    | msim_assume_tgt MSIM_ASSUME_TGT ps1 pt1 fmr2 iP i_src0 k_tgt0 FMR CUR K =>
        simp only [msim_assume_tgt, bind_bind]
        refine ⟨fmr2, ?_, UPD⟩
        apply _msim'.msim_assume_tgt MSIM_ASSUME_TGT ps1 pt1 fmr2 iP
          (ret <- src1 ;; k_src ret)
          (fun u => ret <- k_tgt0 u ;; k_tgt ret) FMR CUR
        intro fmr3 VALID NEW
        exact K fmr3 VALID NEW
    | msim_assume_res_src MSIM_ASSUME_RES_SRC ps1 pt1 fmr2 r0 k_src0 i_tgt0 FMR CUR K =>
        simp only [msim_assume_res_src, bind_bind]
        refine ⟨fmr2, ?_, UPD⟩
        apply _msim'.msim_assume_res_src MSIM_ASSUME_RES_SRC ps1 pt1 fmr2 r0
          (fun u => ret <- k_src0 u ;; k_src ret)
          (ret <- tgt1 ;; k_tgt ret) FMR CUR
        intro fmr3 VALID NEW
        exact K fmr3 VALID NEW
    | msim_assume_res_tgt MSIM_ASSUME_RES_TGT ps1 pt1 fmr2 r0 i_src0 k_tgt0 FMR CUR K =>
        simp only [msim_assume_res_tgt, bind_bind]
        refine ⟨fmr2, ?_, UPD⟩
        apply _msim'.msim_assume_res_tgt MSIM_ASSUME_RES_TGT ps1 pt1 fmr2 r0
          (ret <- src1 ;; k_src ret)
          (fun u => ret <- k_tgt0 u ;; k_tgt ret) FMR CUR
        intro fmr3 VALID NEW
        exact K fmr3 VALID NEW
    | msim_guarantee_src MSIM_GUARANTEE_SRC ps1 pt1 fmr2 iP k_src0 i_tgt0 FMR CUR K =>
        simp only [msim_guarantee_src, bind_bind]
        refine ⟨fmr2, ?_, UPD⟩
        apply _msim'.msim_guarantee_src MSIM_GUARANTEE_SRC ps1 pt1 fmr2 iP
          (fun u => ret <- k_src0 u ;; k_src ret)
          (ret <- tgt1 ;; k_tgt ret) FMR CUR
        intro fmr3 VALID NEW
        exact K fmr3 VALID NEW
    | msim_guarantee_tgt MSIM_GUARANTEE_TGT ps1 pt1 fmr2 iP i_src0 k_tgt0 FMR CUR K =>
        simp only [msim_guarantee_tgt, bind_bind]
        refine ⟨fmr2, ?_, UPD⟩
        apply _msim'.msim_guarantee_tgt MSIM_GUARANTEE_TGT ps1 pt1 fmr2 iP
          (ret <- src1 ;; k_src ret)
          (fun u => ret <- k_tgt0 u ;; k_tgt ret) FMR CUR
        intro fmr3 VALID NEW
        exact K fmr3 VALID NEW
    | msim_spawn MSIM_SPAWN ps1 pt1 fmr2 fn arg k_src0 k_tgt0 K =>
        simp only [msim_spawn_src, msim_spawn_tgt, bind_bind]
        refine ⟨fmr2, ?_, UPD⟩
        apply _msim'.msim_spawn MSIM_SPAWN ps1 pt1 fmr2 fn arg
          (fun tid => ret <- k_src0 tid ;; k_src ret)
          (fun tid => ret <- k_tgt0 tid ;; k_tgt ret)
        intro tid
        exact K tid
    | msim_yield MSIM_YIELD ps1 pt1 fmr2 tid k_src0 k_tgt0 FR INV K =>
        simp only [msim_yield_src, msim_yield_tgt, bind_bind]
        refine ⟨fmr2, ?_, UPD⟩
        apply _msim'.msim_yield MSIM_YIELD ps1 pt1 fmr2 tid
          (fun u => ret <- k_src0 u ;; k_src ret)
          (fun u => ret <- k_tgt0 u ;; k_tgt ret) FR INV
        intro fmr3 VALID INV0
        exact K fmr3 VALID INV0
    | msim_gettid MSIM_GETTID ps1 pt1 fmr2 k_src0 k_tgt0 K =>
        simp only [msim_gettid_src, msim_gettid_tgt, bind_bind]
        refine ⟨fmr2, ?_, UPD⟩
        apply _msim'.msim_gettid MSIM_GETTID ps1 pt1 fmr2
          (fun tid => ret <- k_src0 tid ;; k_src ret)
          (fun tid => ret <- k_tgt0 tid ;; k_tgt ret)
        intro tid
        exact K tid
    | msim_call_none MSIM_CALL_NONE ps1 pt1 fmr2 fn varg k_src0 i_tgt0 CLOSED FUN =>
        simp only [msim_call_src, bind_bind]
        refine ⟨fmr2, ?_, UPD⟩
        exact _msim'.msim_call_none MSIM_CALL_NONE ps1 pt1 fmr2 fn varg
          (fun vret => ret <- k_src0 vret ;; k_src ret)
          (ret <- tgt1 ;; k_tgt ret) CLOSED FUN
    | msim_spawn_none MSIM_SPAWN_NONE ps1 pt1 fmr2 fn varg k_src0 i_tgt0 CLOSED FUN =>
        simp only [msim_spawn_src, bind_bind]
        refine ⟨fmr2, ?_, UPD⟩
        exact _msim'.msim_spawn_none MSIM_SPAWN_NONE ps1 pt1 fmr2 fn varg
          (fun tid => ret <- k_src0 tid ;; k_src ret)
          (ret <- tgt1 ;; k_tgt ret) CLOSED FUN
    | msim_progress MSIM_PROGRESS =>
        rename_i SIM0
        refine ⟨fmr2, ?_, UPD⟩
        apply _msim'.msim_progress MSIM_PROGRESS
          (bind_src src1) (bind_tgt tgt1) fmr2
        cases SIM0 with
        | inl hp =>
            exact Or.inr (CIH Rs Rt RR false false
              (bind_src src1) (bind_tgt tgt1) fmr2
              ⟨rfl, rfl, HEq.rfl, src1, tgt1, HEq.rfl, HEq.rfl, hp⟩)
        | inr hbot => exact False.elim hbot
  · exact ⟨rfl, rfl, HEq.rfl, i_src, i_tgt, HEq.rfl, HEq.rfl, SIM⟩

end MSIM

end CRIS
