/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Modules.LMod
public import CRIS.IrisCompat.Std.ListBasics
public import Paco.gpaco8
public import Paco.gpacotac
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Local simulation

Lean port of `theories/simulations/lsim/LSim.v`.
-/

namespace CRIS

open itreeS
open Iris.Std
open Paco
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

/-! ## Local simulation worlds -/

@[rocq_alias LWorld]
structure LWorld.{g,w} («Σ» : Type (g+1)) : Type (max (g+1) (w+1)) where
  world : Type w
  winit : world
  wf : List world -> lstateT.{g} «Σ» × lstateT.{g} «Σ» -> Prop
  wle : world -> world -> Prop
  wle_refl : (∀ x, wle x x)
  wle_trans : (∀ ⦃x y z⦄, wle x y → wle y z → wle x z)

@[rocq_alias mk_LWorld]
abbrev mk_LWorld {«Σ» : Type (g+1)} (world : Type w) (winit : world)
    (wf : List world -> lstateT.{g} «Σ» × lstateT.{g} «Σ» -> Prop)
    (wle : world -> world -> Prop)
    (wle_refl : (∀ x, wle x x))
    (wle_trans : (∀ ⦃x y z⦄, wle x y → wle y z → wle x z)) : LWorld.{g,w} «Σ» :=
  ⟨world, winit, wf, wle, wle_refl, wle_trans⟩

instance {«Σ» : Type (g+1)} : CoeSort (LWorld.{g,w} «Σ») (Type w) where
  coe := LWorld.world

section LORDER

universe g w

variable {«Σ» : Type (g+1)}
variable (lw : LWorld.{g,w} «Σ»)
variable (my_tid : Nat)

@[rocq_alias le_mine]
def le_mine (w w' : List lw.world) : Prop :=
  w.length <= w'.length /\
    forall wi, w[my_tid]? = some wi ->
      exists wi', w'[my_tid]? = some wi' /\ lw.wle wi wi'

@[rocq_alias le_others]
def le_others (w w' : List lw.world) : Prop :=
  w.length = w'.length /\
    forall i, i ≠ my_tid -> w[i]? = w'[i]?

@[rocq_alias le_mine_refl]
theorem le_mine_refl :
    (∀ x, le_mine lw my_tid x x) := by
  intro w
  constructor
  · exact Nat.le_refl _
  · intro wi hwi
    exact ⟨wi, hwi, lw.wle_refl wi⟩

@[rocq_alias le_mine_trans]
theorem le_mine_trans :
    (∀ ⦃x y z⦄, le_mine lw my_tid x y → le_mine lw my_tid y z → le_mine lw my_tid x z) := by
  intro x y z hxy hyz
  rcases hxy with ⟨hxy_len, hxy_lookup⟩
  rcases hyz with ⟨hyz_len, hyz_lookup⟩
  constructor
  · exact Nat.le_trans hxy_len hyz_len
  · intro wi hx
    rcases hxy_lookup wi hx with ⟨wi', hy, hle_xy⟩
    rcases hyz_lookup wi' hy with ⟨wi'', hz, hle_yz⟩
    exact ⟨wi'', hz, lw.wle_trans hle_xy hle_yz⟩

@[rocq_alias le_others_refl]
theorem le_others_refl : (∀ x, le_others lw my_tid x x) := by
  intro w
  constructor
  · rfl
  · intro i _; rfl

@[rocq_alias le_others_trans]
theorem le_others_trans : (∀ ⦃x y z⦄, le_others lw my_tid x y → le_others lw my_tid y z → le_others lw my_tid x z) := by
  intro x y z hxy hyz
  rcases hxy with ⟨hlen_xy, hlookup_xy⟩
  rcases hyz with ⟨hlen_yz, hlookup_yz⟩
  constructor
  · exact hlen_xy.trans hlen_yz
  · intro i hne
    rw [hlookup_xy i hne, hlookup_yz i hne]

@[rocq_alias le_others_inc]
theorem le_others_inc (w1 w2 : List lw.world) (x : lw.world) :
    le_others lw my_tid w1 w2 ->
      le_others lw my_tid (w1 ++ [x]) (w2 ++ [x]) := by
  intro h
  rcases h with ⟨hlen, hlookup⟩
  constructor
  · simp [hlen]
  · intro i hne
    by_cases hi : i < w1.length
    · rw [Iris.Std.List.lookup_app_l (l2 := [x]) hi]
      have hi2 : i < w2.length := by omega
      rw [Iris.Std.List.lookup_app_l (l2 := [x]) hi2]
      exact hlookup i hne
    · have hge1 : w1.length <= i := Nat.le_of_not_gt hi
      rw [Iris.Std.List.lookup_app_r (l2 := [x]) hge1]
      have hge2 : w2.length <= i := by omega
      rw [Iris.Std.List.lookup_app_r (l2 := [x]) hge2]
      congr

end LORDER

abbrev lsim_state.{g,r} («Σ» : Type (g+1)) (R : Type r) :=
  lstateT.{g} «Σ» × itree (lmodE.{g} «Σ») R

abbrev lsim_rel5.{g,w,r_src,r_tgt} («Σ» : Type (g+1)) (world : Type w)
    (R_src : Type r_src) (R_tgt : Type r_tgt) :=
  Bool -> Bool -> List world ->
    lsim_state.{g} «Σ» R_src ->
    lsim_state.{g} «Σ» R_tgt -> Prop

abbrev lsim_rel.{g,w,r_src,r_tgt} («Σ» : Type (g+1)) (world : Type w) :=
  (R_src : Type r_src) -> (R_tgt : Type r_tgt) ->
    (List world -> lstateT.{g} «Σ» -> lstateT.{g} «Σ» -> R_src -> R_tgt -> Prop) ->
    lsim_rel5.{g} «Σ» world R_src R_tgt

section LSIM

universe g w r_src r_tgt

variable {«Σ» : Type (g+1)}
variable (fl_src : GMap fname (Any.t.{g} -> Citree.{g} (lmodE.{g} «Σ») Any.t.{g}))
variable (fl_tgt : GMap fname (Any.t.{g} -> Citree.{g} (lmodE.{g} «Σ») Any.t.{g}))
variable (lw : LWorld.{g,w} «Σ»)
variable (my_tid : Nat)

local notation "world" => lw.world
local notation "winit" => lw.winit
local notation "wf" => lw.wf

abbrev lsim_call_src {R : Type r}
    (fn : String) (varg : Any.t.{g})
    (k : Any.t.{g} -> itree (lmodE.{g} «Σ») R) :
    itree (lmodE.{g} «Σ») R :=
  x <- trigger (E := callE.{g}) (F := lmodE.{g} «Σ») Any.t.{g}
    (callE.Call fn varg) ;;
  k x

abbrev lsim_call_tgt {R : Type r}
    (fn : String) (varg : Any.t.{g})
    (k : Any.t.{g} -> itree (lmodE.{g} «Σ») R) :
    itree (lmodE.{g} «Σ») R :=
  x <- trigger (E := callE.{g}) (F := lmodE.{g} «Σ») Any.t.{g}
    (callE.Call fn varg) ;;
  k x

abbrev lsim_spawn_src {R : Type r}
    (fn : String) (varg : Any.t.{g})
    (k : Nat -> itree (lmodE.{g} «Σ») R) :
    itree (lmodE.{g} «Σ») R :=
  tid <- trigger (E := callE.{g}) (F := lmodE.{g} «Σ») EventNat.{g}
    (callE.Spawn fn varg) ;;
  k tid.down

abbrev lsim_spawn_tgt {R : Type r}
    (fn : String) (varg : Any.t.{g})
    (k : Nat -> itree (lmodE.{g} «Σ») R) :
    itree (lmodE.{g} «Σ») R :=
  tid <- trigger (E := callE.{g}) (F := lmodE.{g} «Σ») EventNat.{g}
    (callE.Spawn fn varg) ;;
  k tid.down

abbrev lsim_yield_src {R : Type r}
    (tid : Nat) (k : Unit -> itree (lmodE.{g} «Σ») R) :
    itree (lmodE.{g} «Σ») R :=
  trigger (E := callE.{g}) (F := lmodE.{g} «Σ») EventUnit.{g}
    (callE.Yield tid) ;;;
  k ()

abbrev lsim_yield_tgt {R : Type r}
    (tid : Nat) (k : Unit -> itree (lmodE.{g} «Σ») R) :
    itree (lmodE.{g} «Σ») R :=
  trigger (E := callE.{g}) (F := lmodE.{g} «Σ») EventUnit.{g}
    (callE.Yield tid) ;;;
  k ()

abbrev lsim_gettid_src {R : Type r}
    (k : Nat -> itree (lmodE.{g} «Σ») R) :
    itree (lmodE.{g} «Σ») R :=
  tid <- trigger (E := callE.{g}) (F := lmodE.{g} «Σ») EventNat.{g}
    callE.GetTid ;;
  k tid.down

abbrev lsim_gettid_tgt {R : Type r}
    (k : Nat -> itree (lmodE.{g} «Σ») R) :
    itree (lmodE.{g} «Σ») R :=
  tid <- trigger (E := callE.{g}) (F := lmodE.{g} «Σ») EventNat.{g}
    callE.GetTid ;;
  k tid.down

abbrev lsim_io_src {R : Type r} {O I : Type (g+1)}
    (fn : String) (varg : O) (k : I -> itree (lmodE.{g} «Σ») R) :
    itree (lmodE.{g} «Σ») R :=
  x <- trigger (E := coreE.{g}) (F := lmodE.{g} «Σ») I
    (coreE.IO (O := O) (I := I) fn varg) ;;
  k x

abbrev lsim_io_tgt {R : Type r} {O I : Type (g+1)}
    (fn : String) (varg : O) (k : I -> itree (lmodE.{g} «Σ») R) :
    itree (lmodE.{g} «Σ») R :=
  x <- trigger (E := coreE.{g}) (F := lmodE.{g} «Σ») I
    (coreE.IO (O := O) (I := I) fn varg) ;;
  k x

abbrev lsim_choose_src {R : Type r}
    (X : Type (g+1)) (k : X -> itree (lmodE.{g} «Σ») R) :
    itree (lmodE.{g} «Σ») R :=
  x <- trigger (E := coreE.{g}) (F := lmodE.{g} «Σ») X (coreE.Choose X) ;;
  k x

abbrev lsim_choose_tgt {R : Type r}
    (X : Type (g+1)) (k : X -> itree (lmodE.{g} «Σ») R) :
    itree (lmodE.{g} «Σ») R :=
  x <- trigger (E := coreE.{g}) (F := lmodE.{g} «Σ») X (coreE.Choose X) ;;
  k x

abbrev lsim_take_src {R : Type r}
    (X : Type (g+1)) (k : X -> itree (lmodE.{g} «Σ») R) :
    itree (lmodE.{g} «Σ») R :=
  x <- trigger (E := coreE.{g}) (F := lmodE.{g} «Σ») X (coreE.Take X) ;;
  k x

abbrev lsim_take_tgt {R : Type r}
    (X : Type (g+1)) (k : X -> itree (lmodE.{g} «Σ») R) :
    itree (lmodE.{g} «Σ») R :=
  x <- trigger (E := coreE.{g}) (F := lmodE.{g} «Σ») X (coreE.Take X) ;;
  k x

abbrev lsim_supdate_src {R : Type r}
    {X : Type (g+1)} (run : lstateT.{g} «Σ» -> lstateT.{g} «Σ» × X)
    (k : X -> itree (lmodE.{g} «Σ») R) :
    itree (lmodE.{g} «Σ») R :=
  x <- trigger (E := lstateE.{g} «Σ») (F := lmodE.{g} «Σ») X
    (lstateE.SUpdate run) ;;
  k x

abbrev lsim_supdate_tgt {R : Type r}
    {X : Type (g+1)} (run : lstateT.{g} «Σ» -> lstateT.{g} «Σ» × X)
    (k : X -> itree (lmodE.{g} «Σ») R) :
    itree (lmodE.{g} «Σ») R :=
  x <- trigger (E := lstateE.{g} «Σ») (F := lmodE.{g} «Σ») X
    (lstateE.SUpdate run) ;;
  k x

/-! ## One-step local simulation -/

@[rocq_alias lsim_def]
inductive lsim_def
    (lsim : lsim_rel.{g,w,r_src,r_tgt} «Σ» world)
    {R_src : Type r_src} {R_tgt : Type r_tgt}
    (RR : List world -> lstateT.{g} «Σ» -> lstateT.{g} «Σ» -> R_src -> R_tgt -> Prop)
    (self : lsim_rel5.{g} «Σ» world R_src R_tgt) :
    lsim_rel5.{g} «Σ» world R_src R_tgt where
  | lsim_ret
      (ps pt : Bool) (w w0 : List world) (st_src st_tgt : lstateT.{g} «Σ»)
      (v_src : R_src) (v_tgt : R_tgt)
      (WLE : le_others lw my_tid w w0)
      («RET» : RR w0 st_src st_tgt v_src v_tgt) :
      lsim_def lsim RR self ps pt w (st_src, Ret v_src) (st_tgt, Ret v_tgt)
  | lsim_call
      (ps pt : Bool) (w w0 : List world) (st_src st_tgt : lstateT.{g} «Σ»)
      (fn : String) (varg : Any.t.{g})
      (k_src : Any.t.{g} -> itree (lmodE.{g} «Σ») R_src)
      (k_tgt : Any.t.{g} -> itree (lmodE.{g} «Σ») R_tgt)
      (WLE : le_others lw my_tid w w0)
      (WF : wf w0 (st_src, st_tgt))
      (K : forall w1 vret st_src0 st_tgt0,
          le_mine lw my_tid w0 w1 -> wf w1 (st_src0, st_tgt0) ->
            self true true w1 (st_src0, k_src vret) (st_tgt0, k_tgt vret)) :
      lsim_def lsim RR self ps pt w
        (st_src, lsim_call_src (fn := fn) (varg := varg) k_src)
        (st_tgt, lsim_call_tgt (fn := fn) (varg := varg) k_tgt)
  | lsim_io
      (ps pt : Bool) (w : List world) (st_src st_tgt : lstateT.{g} «Σ»)
      (O I : Type (g+1)) (fn : String) (varg : O)
      (k_src : I -> itree (lmodE.{g} «Σ») R_src)
      (k_tgt : I -> itree (lmodE.{g} «Σ») R_tgt)
      (K : forall vret : I,
          self true true w (st_src, k_src vret) (st_tgt, k_tgt vret)) :
      lsim_def lsim RR self ps pt w
        (st_src, lsim_io_src (O := O) (I := I) (fn := fn) (varg := varg) k_src)
        (st_tgt, lsim_io_tgt (O := O) (I := I) (fn := fn) (varg := varg) k_tgt)
  | lsim_inline_src
      (ps pt : Bool) (w : List world) (st_src st_tgt : lstateT.{g} «Σ»)
      (f : Any.t.{g} -> Citree.{g} (lmodE.{g} «Σ») Any.t.{g})
      (fn : String) (varg : Any.t.{g})
      (k_src : Any.t.{g} -> itree (lmodE.{g} «Σ») R_src)
      (i_tgt : itree (lmodE.{g} «Σ») R_tgt)
      (FUN : PartialMap.get? fl_src (fname.funid fn) = some f)
      (K : self true pt w
          (st_src, x <- f varg ;; Tau (k_src x))
          (st_tgt, i_tgt)) :
      lsim_def lsim RR self ps pt w
        (st_src, lsim_call_src (fn := fn) (varg := varg) k_src)
        (st_tgt, i_tgt)
  | lsim_inline_tgt
      (ps pt : Bool) (w : List world) (st_src st_tgt : lstateT.{g} «Σ»)
      (f : Any.t.{g} -> Citree.{g} (lmodE.{g} «Σ») Any.t.{g})
      (fn : String) (varg : Any.t.{g})
      (i_src : itree (lmodE.{g} «Σ») R_src)
      (k_tgt : Any.t.{g} -> itree (lmodE.{g} «Σ») R_tgt)
      (FUN : PartialMap.get? fl_tgt (fname.funid fn) = some f)
      (K : self ps true w
          (st_src, i_src)
          (st_tgt, x <- f varg ;; Tau (k_tgt x))) :
      lsim_def lsim RR self ps pt w
        (st_src, i_src)
        (st_tgt, lsim_call_tgt (fn := fn) (varg := varg) k_tgt)
  | lsim_tau_src
      (ps pt : Bool) (w : List world) (st_src st_tgt : lstateT.{g} «Σ»)
      (i_src : itree (lmodE.{g} «Σ») R_src)
      (i_tgt : itree (lmodE.{g} «Σ») R_tgt)
      (K : self true pt w (st_src, i_src) (st_tgt, i_tgt)) :
      lsim_def lsim RR self ps pt w (st_src, Tau i_src) (st_tgt, i_tgt)
  | lsim_tau_tgt
      (ps pt : Bool) (w : List world) (st_src st_tgt : lstateT.{g} «Σ»)
      (i_src : itree (lmodE.{g} «Σ») R_src)
      (i_tgt : itree (lmodE.{g} «Σ») R_tgt)
      (K : self ps true w (st_src, i_src) (st_tgt, i_tgt)) :
      lsim_def lsim RR self ps pt w (st_src, i_src) (st_tgt, Tau i_tgt)
  | lsim_choose_src
      (ps pt : Bool) (w : List world) (st_src st_tgt : lstateT.{g} «Σ»)
      (X : Type (g+1)) (x : X)
      (k_src : X -> itree (lmodE.{g} «Σ») R_src)
      (i_tgt : itree (lmodE.{g} «Σ») R_tgt)
      (K : self true pt w (st_src, k_src x) (st_tgt, i_tgt)) :
      lsim_def lsim RR self ps pt w
        (st_src, lsim_choose_src (X := X) k_src) (st_tgt, i_tgt)
  | lsim_choose_tgt
      (ps pt : Bool) (w : List world) (st_src st_tgt : lstateT.{g} «Σ»)
      (X : Type (g+1))
      (i_src : itree (lmodE.{g} «Σ») R_src)
      (k_tgt : X -> itree (lmodE.{g} «Σ») R_tgt)
      (K : forall x : X, self ps true w (st_src, i_src) (st_tgt, k_tgt x)) :
      lsim_def lsim RR self ps pt w
        (st_src, i_src) (st_tgt, lsim_choose_tgt (X := X) k_tgt)
  | lsim_take_src
      (ps pt : Bool) (w : List world) (st_src st_tgt : lstateT.{g} «Σ»)
      (X : Type (g+1))
      (k_src : X -> itree (lmodE.{g} «Σ») R_src)
      (i_tgt : itree (lmodE.{g} «Σ») R_tgt)
      (K : forall x : X, self true pt w (st_src, k_src x) (st_tgt, i_tgt)) :
      lsim_def lsim RR self ps pt w
        (st_src, lsim_take_src (X := X) k_src) (st_tgt, i_tgt)
  | lsim_take_tgt
      (ps pt : Bool) (w : List world) (st_src st_tgt : lstateT.{g} «Σ»)
      (X : Type (g+1)) (x : X)
      (i_src : itree (lmodE.{g} «Σ») R_src)
      (k_tgt : X -> itree (lmodE.{g} «Σ») R_tgt)
      (K : self ps true w (st_src, i_src) (st_tgt, k_tgt x)) :
      lsim_def lsim RR self ps pt w
        (st_src, i_src) (st_tgt, lsim_take_tgt (X := X) k_tgt)
  | lsim_supdate_src
      (ps pt : Bool) (w : List world) (st_src st_tgt : lstateT.{g} «Σ»)
      (X : Type (g+1))
      (k_src : X -> itree (lmodE.{g} «Σ») R_src)
      (i_tgt : itree (lmodE.{g} «Σ») R_tgt)
      (run : lstateT.{g} «Σ» -> lstateT.{g} «Σ» × X)
      (K : self true pt w
          ((run st_src).1, k_src (run st_src).2) (st_tgt, i_tgt)) :
      lsim_def lsim RR self ps pt w
        (st_src, lsim_supdate_src (X := X) run k_src) (st_tgt, i_tgt)
  | lsim_supdate_tgt
      (ps pt : Bool) (w : List world) (st_src st_tgt : lstateT.{g} «Σ»)
      (X : Type (g+1))
      (i_src : itree (lmodE.{g} «Σ») R_src)
      (k_tgt : X -> itree (lmodE.{g} «Σ») R_tgt)
      (run : lstateT.{g} «Σ» -> lstateT.{g} «Σ» × X)
      (K : self ps true w
          (st_src, i_src) ((run st_tgt).1, k_tgt (run st_tgt).2)) :
      lsim_def lsim RR self ps pt w
        (st_src, i_src) (st_tgt, lsim_supdate_tgt (X := X) run k_tgt)
  | lsim_spawn
      (ps pt : Bool) (w : List world) (st_src st_tgt : lstateT.{g} «Σ»)
      (fn : String) (varg : Any.t.{g})
      (k_src : Nat -> itree (lmodE.{g} «Σ») R_src)
      (k_tgt : Nat -> itree (lmodE.{g} «Σ») R_tgt)
      (K : forall tid,
          self true true (w ++ [winit]) (st_src, k_src tid) (st_tgt, k_tgt tid)) :
      lsim_def lsim RR self ps pt w
        (st_src, lsim_spawn_src (fn := fn) (varg := varg) k_src)
        (st_tgt, lsim_spawn_tgt (fn := fn) (varg := varg) k_tgt)
  | lsim_yield
      (ps pt : Bool) (w w0 : List world) (st_src st_tgt : lstateT.{g} «Σ»)
      (tid : Nat)
      (k_src : Unit -> itree (lmodE.{g} «Σ») R_src)
      (k_tgt : Unit -> itree (lmodE.{g} «Σ») R_tgt)
      (WLE : le_others lw my_tid w w0)
      (WF : wf w0 (st_src, st_tgt))
      (K : forall w1 st_src0 st_tgt0,
          le_mine lw my_tid w0 w1 -> wf w1 (st_src0, st_tgt0) ->
            self true true w1 (st_src0, k_src ()) (st_tgt0, k_tgt ())) :
      lsim_def lsim RR self ps pt w
        (st_src, lsim_yield_src (tid := tid) k_src)
        (st_tgt, lsim_yield_tgt (tid := tid) k_tgt)
  | lsim_gettid
      (ps pt : Bool) (w : List world) (st_src st_tgt : lstateT.{g} «Σ»)
      (k_src : Nat -> itree (lmodE.{g} «Σ») R_src)
      (k_tgt : Nat -> itree (lmodE.{g} «Σ») R_tgt)
      (K : forall tid : Nat,
          self true true w (st_src, k_src tid) (st_tgt, k_tgt tid)) :
      lsim_def lsim RR self ps pt w
        (st_src, lsim_gettid_src k_src) (st_tgt, lsim_gettid_tgt k_tgt)
  | lsim_call_none
      (ps pt : Bool) (w : List world) (st_src st_tgt : lstateT.{g} «Σ»)
      (fn : String) (varg : Any.t.{g})
      (k_src : Any.t.{g} -> itree (lmodE.{g} «Σ») R_src)
      (i_tgt : itree (lmodE.{g} «Σ») R_tgt)
      (FUN : PartialMap.get? fl_src (fname.funid fn) = none) :
      lsim_def lsim RR self ps pt w
        (st_src, lsim_call_src (fn := fn) (varg := varg) k_src)
        (st_tgt, i_tgt)
  | lsim_spawn_none
      (ps pt : Bool) (w : List world) (st_src st_tgt : lstateT.{g} «Σ»)
      (fn : String) (varg : Any.t.{g})
      (k_src : Nat -> itree (lmodE.{g} «Σ») R_src)
      (i_tgt : itree (lmodE.{g} «Σ») R_tgt)
      (FUN : PartialMap.get? fl_src (fname.funid fn) = none) :
      lsim_def lsim RR self ps pt w
        (st_src, lsim_spawn_src (fn := fn) (varg := varg) k_src)
        (st_tgt, i_tgt)
  | lsim_progress
      (w w0 : List world) (st_src : lstateT.{g} «Σ») (st_tgt : lstateT.{g} «Σ»)
      (i_src : itree (lmodE.{g} «Σ») R_src)
      (i_tgt : itree (lmodE.{g} «Σ») R_tgt)
      (WLE : le_others lw my_tid w w0)
      (SIM : lsim R_src R_tgt RR false false w0 (st_src, i_src) (st_tgt, i_tgt)) :
      lsim_def lsim RR self true true w (st_src, i_src) (st_tgt, i_tgt)

@[rocq_alias _lsim]
inductive _lsim
    (lsim : lsim_rel.{g,w,r_src,r_tgt} «Σ» world)
    {R_src : Type r_src} {R_tgt : Type r_tgt}
    (RR : List world -> lstateT.{g} «Σ» -> lstateT.{g} «Σ» -> R_src -> R_tgt -> Prop) :
    lsim_rel5.{g} «Σ» world R_src R_tgt where
  | _lsim_intro {ps pt w src tgt}
      (SAT : lsim_def (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw)
        (my_tid := my_tid) lsim RR (_lsim lsim RR)
        ps pt w src tgt) :
      _lsim lsim RR ps pt w src tgt

@[rocq_alias final_rel]
def final_rel (RR : List world -> lstateT.{g} «Σ» × lstateT.{g} «Σ» -> Prop)
    (w0 w1 : List world) (st_src : lstateT.{g} «Σ») (st_tgt : lstateT.{g} «Σ»)
    (ret_src : Any.t.{g}) (ret_tgt : Any.t.{g}) : Prop :=
  le_mine lw my_tid w0 w1 /\ RR w1 (st_src, st_tgt) /\ ret_src = ret_tgt

@[rocq_alias lsim]
def lsim (RR : List world -> lstateT.{g} «Σ» × lstateT.{g} «Σ» -> Prop)
    (w0 : List world) :
    lsim_rel5.{g} «Σ» world
      (Any.t.{g}) (Any.t.{g}) :=
  paco8 (_lsim (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw)
    (my_tid := my_tid)) Bot8
    (Any.t.{g}) (Any.t.{g})
    (final_rel (lw := lw) (my_tid := my_tid) RR w0)

@[rocq_alias sim_fsem]
def sim_fsem
    (it_src : Any.t.{g} -> Citree.{g} (lmodE.{g} «Σ») Any.t.{g})
    (it_tgt : Any.t.{g} -> Citree.{g} (lmodE.{g} «Σ») Any.t.{g}) : Prop :=
  forall w mrs_src mrs_tgt arg,
    my_tid < w.length ->
    wf w (mrs_src, mrs_tgt) ->
      lsim (fl_src := fl_src) (fl_tgt := fl_tgt) (lw := lw)
        (my_tid := my_tid) wf w
        false false w (mrs_src, it_src arg) (mrs_tgt, it_tgt arg)

end LSIM

end CRIS
