/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Common
public import Paco.gpaco7
public import Paco.pacotac

@[expose] public section

set_option linter.style.nameCheck false
set_option linter.unusedVariables false

namespace CRIS

open itreeS
open Paco

/-!
# Global simulation

Lean port of `theories/simulations/gsim/GSim.v`.

`gsim` is a simulation relation between two `coreE` interaction trees.  The
monomorphic Coq baseline uses one event universe; Lean keeps separate
source/target result universes while the event payload universe is fixed by
`g`.
-/

@[rocq_alias smj]
inductive smj : Type where
  | smj_top
  | smj_mid
  | smj_bot

export smj (smj_top smj_mid smj_bot)

@[rocq_alias smj_ltb]
def smj_ltb (m1 m2 : smj) : Bool :=
  match m1, m2 with
  | smj_bot, smj_top => true
  | smj_bot, smj_mid => true
  | smj_mid, smj_top => true
  | _, _ => false

@[rocq_alias smj_leb]
def smj_leb (m1 m2 : smj) : Bool :=
  !(smj_ltb m2 m1)

@[rocq_alias smj_le]
def smj_le (m1 m2 : smj) : Prop :=
  m1 = m2 ∨ smj_ltb m1 m2 = true

private theorem smj_le_refl (m : smj) : smj_le m m :=
  Or.inl rfl

private def smj_rank : smj → Nat
  | smj_bot => 0
  | smj_mid => 1
  | smj_top => 2

private theorem smj_ltb_iff_rank {m1 m2 : smj} :
    smj_ltb m1 m2 = true ↔ smj_rank m1 < smj_rank m2 := by
  cases m1 <;> cases m2 <;> simp [smj_ltb, smj_rank]

@[rocq_alias smj_ltb_trans]
instance smj_ltb_trans :
    Trans (fun m1 m2 : smj => smj_ltb m1 m2 = true)
      (fun m1 m2 : smj => smj_ltb m1 m2 = true)
      (fun m1 m2 : smj => smj_ltb m1 m2 = true) where
  trans := by
    intro m1 m2 m3 LT1 LT2
    exact smj_ltb_iff_rank.2
      (Nat.lt_trans (smj_ltb_iff_rank.1 LT1) (smj_ltb_iff_rank.1 LT2))

private theorem smj_ltb_le_trans {m0 m1 m2 : smj}
    (LT : smj_ltb m0 m1 = true) (LE : smj_le m1 m2) :
    smj_ltb m0 m2 = true := by
  cases LE with
  | inl EQ =>
      subst EQ
      exact LT
  | inr LT' =>
      exact smj_ltb_iff_rank.2
        (Nat.lt_trans (smj_ltb_iff_rank.1 LT) (smj_ltb_iff_rank.1 LT'))

@[rocq_alias smj_lt_mid_top]
theorem smj_lt_mid_top :
    smj_ltb smj_mid smj_top = true := by
  rfl

@[rocq_alias smj_le_bot]
theorem smj_le_bot (m : smj) :
    smj_le smj_bot m := by
  cases m <;> simp [smj_le, smj_ltb]

abbrev GSimRel.{g,r0,r1} :=
  ∀ (R0 : Type r0) (R1 : Type r1), (R0 → R1 → Prop) →
    smj → smj →
    itree coreE.{g} R0 →
    itree coreE.{g} R1 → Prop

@[rocq_alias gsim_def]
inductive gsim_def.{g,r0,r1}
    (gsim : GSimRel.{g,r0,r1})
    {R0 : Type r0} {R1 : Type r1} (RR : R0 → R1 → Prop)
    (self :
      smj → smj →
        itree coreE.{g} R0 →
        itree coreE.{g} R1 → Prop) :
    smj → smj →
      itree coreE.{g} R0 →
      itree coreE.{g} R1 → Prop where
  | gsim_ret (ps pt : smj) (r_src : R0) (r_tgt : R1)
      (SIM : RR r_src r_tgt) :
      gsim_def gsim RR self ps pt
        (Ret (E := coreE.{g}) (R := R0) r_src)
        (Ret (E := coreE.{g}) (R := R1) r_tgt)
  | gsim_io (ps pt ps0 pt0 : smj)
      (O I : Type (g+1))
      (ktr_src0 : I →
        itree coreE.{g} R0)
      (ktr_tgt0 : I →
        itree coreE.{g} R1)
      (fn : String) (varg : O)
      (SIM : ∀ x_src x_tgt : I, x_src = x_tgt →
        self ps0 pt0
          (ktr_src0 x_src)
          (ktr_tgt0 x_tgt)) :
      gsim_def gsim RR self ps pt
        (ITree.bind
          (ITree.trigger (E := coreE.{g}) I
            (coreE.IO (O := O) (I := I) fn varg)) ktr_src0)
        (ITree.bind
          (ITree.trigger (E := coreE.{g}) I
            (coreE.IO (O := O) (I := I) fn varg)) ktr_tgt0)
  | gsim_tauL (ps pt ps0 : smj)
      (itr_src0 : itree coreE.{g} R0)
      (itr_tgt0 : itree coreE.{g} R1)
      (SIM : self ps0 pt itr_src0 itr_tgt0) :
      gsim_def gsim RR self ps pt
        (Tau itr_src0)
        itr_tgt0
  | gsim_tauR (ps pt pt0 : smj)
      (itr_src0 : itree coreE.{g} R0)
      (itr_tgt0 : itree coreE.{g} R1)
      (SIM : self ps pt0 itr_src0 itr_tgt0) :
      gsim_def gsim RR self ps pt
        itr_src0
        (Tau itr_tgt0)
  | gsim_chooseL (ps pt ps0 : smj)
      (X : Type (g+1))
      (ktr_src0 : X → itree coreE.{g} R0)
      (itr_tgt0 : itree coreE.{g} R1)
      (x : X)
      (SIM : self ps0 pt (ktr_src0 (x)) itr_tgt0) :
      gsim_def gsim RR self ps pt
        (ITree.bind
          (ITree.trigger (E := coreE.{g}) X (coreE.Choose X)) ktr_src0)
        itr_tgt0
  | gsim_chooseR (ps pt pt0 : smj)
      (X : Type (g+1))
      (itr_src0 : itree coreE.{g} R0)
      (ktr_tgt0 : X → itree coreE.{g} R1)
      (SIM : ∀ x : X, self ps pt0 itr_src0 (ktr_tgt0 (x))) :
      gsim_def gsim RR self ps pt
        itr_src0
        (ITree.bind
          (ITree.trigger (E := coreE.{g}) X (coreE.Choose X)) ktr_tgt0)
  | gsim_takeL (ps pt ps0 : smj)
      (X : Type (g+1))
      (ktr_src0 : X → itree coreE.{g} R0)
      (itr_tgt0 : itree coreE.{g} R1)
      (SIM : ∀ x : X, self ps0 pt (ktr_src0 (x)) itr_tgt0) :
      gsim_def gsim RR self ps pt
        (ITree.bind
          (ITree.trigger (E := coreE.{g}) X (coreE.Take X)) ktr_src0)
        itr_tgt0
  | gsim_takeR (ps pt pt0 : smj)
      (X : Type (g+1))
      (itr_src0 : itree coreE.{g} R0)
      (ktr_tgt0 : X → itree coreE.{g} R1)
      (x : X)
      (SIM : self ps pt0 itr_src0 (ktr_tgt0 (x))) :
      gsim_def gsim RR self ps pt
        itr_src0
        (ITree.bind
          (ITree.trigger (E := coreE.{g}) X (coreE.Take X)) ktr_tgt0)
  | gsim_progress (ps pt ps0 pt0 : smj)
      (itr_src : itree coreE.{g} R0)
      (itr_tgt : itree coreE.{g} R1)
      (SIM : gsim R0 R1 RR ps0 pt0 itr_src itr_tgt)
      (DECS : smj_ltb ps0 ps = true)
      (DECT : smj_ltb pt0 pt = true) :
      gsim_def gsim RR self ps pt itr_src itr_tgt

@[rocq_alias gsim_def_mon]
theorem gsim_def_mon
    {gsim gsim' : GSimRel.{g,r0,r1}}
    {R_src : Type r0} {R_tgt : Type r1} {RR : R_src → R_tgt → Prop}
    {P P' :
      smj → smj →
        itree coreE.{g} R_src →
        itree coreE.{g} R_tgt → Prop}
    (LESIM : gsim <7= gsim') (LE : P <4= P') :
    @gsim_def.{g,r0,r1} gsim R_src R_tgt RR P <4= gsim_def gsim' RR P' := by
  intro ps pt itr_src itr_tgt PR
  cases PR with
  | gsim_ret r_src r_tgt SIM =>
      exact gsim_def.gsim_ret ps pt r_src r_tgt SIM
  | gsim_io ps0 pt0 O I ktr_src0 ktr_tgt0 fn varg SIM =>
      exact gsim_def.gsim_io ps pt ps0 pt0 O I ktr_src0 ktr_tgt0 fn varg
        (fun x_src x_tgt EQ => LE ps0 pt0 _ _ (SIM x_src x_tgt EQ))
  | gsim_tauL ps0 itr_src0 itr_tgt0 SIM =>
      exact gsim_def.gsim_tauL ps pt ps0 itr_src0 itr_tgt
        (LE ps0 pt _ _ SIM)
  | gsim_tauR pt0 itr_src0 itr_tgt0 SIM =>
      exact gsim_def.gsim_tauR ps pt pt0 itr_src itr_tgt0
        (LE ps pt0 _ _ SIM)
  | gsim_chooseL ps0 X ktr_src0 itr_tgt0 x SIM =>
      exact gsim_def.gsim_chooseL ps pt ps0 X ktr_src0 itr_tgt x
        (LE ps0 pt _ _ SIM)
  | gsim_chooseR pt0 X itr_src0 ktr_tgt0 SIM =>
      exact gsim_def.gsim_chooseR ps pt pt0 X itr_src ktr_tgt0
        (fun x => LE ps pt0 _ _ (SIM x))
  | gsim_takeL ps0 X ktr_src0 itr_tgt0 SIM =>
      exact gsim_def.gsim_takeL ps pt ps0 X ktr_src0 itr_tgt
        (fun x => LE ps0 pt _ _ (SIM x))
  | gsim_takeR pt0 X itr_src0 ktr_tgt0 x SIM =>
      exact gsim_def.gsim_takeR ps pt pt0 X itr_src ktr_tgt0 x
        (LE ps pt0 _ _ SIM)
  | gsim_progress ps0 pt0 itr_src itr_tgt SIM DECS DECT =>
      exact gsim_def.gsim_progress ps pt ps0 pt0 itr_src itr_tgt
        (LESIM _ _ _ _ _ _ _ SIM) DECS DECT

@[rocq_alias _gsim]
inductive _gsim.{g,r0,r1} (gsim : GSimRel.{g,r0,r1})
    {R0 : Type r0} {R1 : Type r1} (RR : R0 → R1 → Prop)
    : smj → smj →
      itree coreE.{g} R0 →
      itree coreE.{g} R1 → Prop where
  | gsim_ret (ps pt : smj) (r_src : R0) (r_tgt : R1)
      (SIM : RR r_src r_tgt) :
      _gsim gsim RR ps pt
        (Ret (E := coreE.{g}) (R := R0) r_src)
        (Ret (E := coreE.{g}) (R := R1) r_tgt)
  | gsim_io (ps pt ps0 pt0 : smj)
      (O I : Type (g+1))
      (ktr_src0 : I →
        itree coreE.{g} R0)
      (ktr_tgt0 : I →
        itree coreE.{g} R1)
      (fn : String) (varg : O)
      (SIM : ∀ x_src x_tgt : I, x_src = x_tgt →
        _gsim gsim RR ps0 pt0
          (ktr_src0 x_src)
          (ktr_tgt0 x_tgt)) :
      _gsim gsim RR ps pt
        (ITree.bind
          (ITree.trigger (E := coreE.{g}) I
            (coreE.IO (O := O) (I := I) fn varg)) ktr_src0)
        (ITree.bind
          (ITree.trigger (E := coreE.{g}) I
            (coreE.IO (O := O) (I := I) fn varg)) ktr_tgt0)
  | gsim_tauL (ps pt ps0 : smj)
      (itr_src0 : itree coreE.{g} R0)
      (itr_tgt0 : itree coreE.{g} R1)
      (SIM : _gsim gsim RR ps0 pt itr_src0 itr_tgt0) :
      _gsim gsim RR ps pt (Tau itr_src0) itr_tgt0
  | gsim_tauR (ps pt pt0 : smj)
      (itr_src0 : itree coreE.{g} R0)
      (itr_tgt0 : itree coreE.{g} R1)
      (SIM : _gsim gsim RR ps pt0 itr_src0 itr_tgt0) :
      _gsim gsim RR ps pt itr_src0 (Tau itr_tgt0)
  | gsim_chooseL (ps pt ps0 : smj)
      (X : Type (g+1))
      (ktr_src0 : X → itree coreE.{g} R0)
      (itr_tgt0 : itree coreE.{g} R1)
      (x : X)
      (SIM : _gsim gsim RR ps0 pt (ktr_src0 (x)) itr_tgt0) :
      _gsim gsim RR ps pt
        (ITree.bind
          (ITree.trigger (E := coreE.{g}) X (coreE.Choose X)) ktr_src0)
        itr_tgt0
  | gsim_chooseR (ps pt pt0 : smj)
      (X : Type (g+1))
      (itr_src0 : itree coreE.{g} R0)
      (ktr_tgt0 : X → itree coreE.{g} R1)
      (SIM : ∀ x : X, _gsim gsim RR ps pt0 itr_src0 (ktr_tgt0 (x))) :
      _gsim gsim RR ps pt itr_src0
        (ITree.bind
          (ITree.trigger (E := coreE.{g}) X (coreE.Choose X)) ktr_tgt0)
  | gsim_takeL (ps pt ps0 : smj)
      (X : Type (g+1))
      (ktr_src0 : X → itree coreE.{g} R0)
      (itr_tgt0 : itree coreE.{g} R1)
      (SIM : ∀ x : X, _gsim gsim RR ps0 pt (ktr_src0 (x)) itr_tgt0) :
      _gsim gsim RR ps pt
        (ITree.bind
          (ITree.trigger (E := coreE.{g}) X (coreE.Take X)) ktr_src0)
        itr_tgt0
  | gsim_takeR (ps pt pt0 : smj)
      (X : Type (g+1))
      (itr_src0 : itree coreE.{g} R0)
      (ktr_tgt0 : X → itree coreE.{g} R1)
      (x : X)
      (SIM : _gsim gsim RR ps pt0 itr_src0 (ktr_tgt0 (x))) :
      _gsim gsim RR ps pt itr_src0
        (ITree.bind
          (ITree.trigger (E := coreE.{g}) X (coreE.Take X)) ktr_tgt0)
  | gsim_progress (ps pt ps0 pt0 : smj)
      (itr_src : itree coreE.{g} R0)
      (itr_tgt : itree coreE.{g} R1)
      (SIM : gsim R0 R1 RR ps0 pt0 itr_src itr_tgt)
      (DECS : smj_ltb ps0 ps = true)
      (DECT : smj_ltb pt0 pt = true) :
      _gsim gsim RR ps pt itr_src itr_tgt

namespace _gsim

@[rocq_alias _gsim_intro]
theorem _gsim_intro
    {gsim : GSimRel.{g,r0,r1}}
    {R0 : Type r0} {R1 : Type r1} {RR : R0 → R1 → Prop}
    {ps pt : smj}
    {isrc : itree coreE.{g} R0}
    {itgt : itree coreE.{g} R1}
    (SIM : @gsim_def.{g,r0,r1} gsim R0 R1 RR (_gsim gsim RR) ps pt isrc itgt) :
    _gsim gsim RR ps pt isrc itgt := by
  cases SIM with
  | gsim_ret r_src r_tgt SIM =>
      exact _gsim.gsim_ret ps pt r_src r_tgt SIM
  | gsim_io ps0 pt0 O I ktr_src0 ktr_tgt0 fn varg SIM =>
      exact _gsim.gsim_io ps pt ps0 pt0 O I ktr_src0 ktr_tgt0 fn varg SIM
  | gsim_tauL ps0 itr_src0 itr_tgt0 SIM =>
      exact _gsim.gsim_tauL ps pt ps0 itr_src0 itgt SIM
  | gsim_tauR pt0 itr_src0 itr_tgt0 SIM =>
      exact _gsim.gsim_tauR ps pt pt0 isrc itr_tgt0 SIM
  | gsim_chooseL ps0 X ktr_src0 itr_tgt0 x SIM =>
      exact _gsim.gsim_chooseL ps pt ps0 X ktr_src0 itgt x SIM
  | gsim_chooseR pt0 X itr_src0 ktr_tgt0 SIM =>
      exact _gsim.gsim_chooseR ps pt pt0 X isrc ktr_tgt0 SIM
  | gsim_takeL ps0 X ktr_src0 itr_tgt0 SIM =>
      exact _gsim.gsim_takeL ps pt ps0 X ktr_src0 itgt SIM
  | gsim_takeR pt0 X itr_src0 ktr_tgt0 x SIM =>
      exact _gsim.gsim_takeR ps pt pt0 X isrc ktr_tgt0 x SIM
  | gsim_progress ps0 pt0 itr_src itr_tgt SIM DECS DECT =>
      exact _gsim.gsim_progress ps pt ps0 pt0 isrc itgt SIM DECS DECT

end _gsim

@[rocq_alias gsim_tarski]
theorem gsim_tarski
    {gsim : GSimRel.{g,r0,r1}}
    {R0 : Type r0} {R1 : Type r1} (RR : R0 → R1 → Prop)
    (P :
      smj → smj →
        itree coreE.{g} R0 →
        itree coreE.{g} R1 → Prop)
    (SIM : gsim_def gsim RR P <4= P) :
    _gsim gsim RR <4= P := by
  intro ps pt isrc itgt PR
  induction PR with
  | gsim_ret ps' pt' r_src r_tgt H =>
      exact SIM ps' pt' _ _ (gsim_def.gsim_ret ps' pt' r_src r_tgt H)
  | gsim_io ps' pt' ps0 pt0 O I ktr_src0 ktr_tgt0 fn varg H IH =>
      exact SIM ps' pt' _ _ (gsim_def.gsim_io ps' pt' ps0 pt0 O I
        ktr_src0 ktr_tgt0 fn varg IH)
  | gsim_tauL ps' pt' ps0 itr_src0 itr_tgt0 H IH =>
      exact SIM ps' pt' _ _ (gsim_def.gsim_tauL ps' pt' ps0 itr_src0 itr_tgt0 IH)
  | gsim_tauR ps' pt' pt0 itr_src0 itr_tgt0 H IH =>
      exact SIM ps' pt' _ _ (gsim_def.gsim_tauR ps' pt' pt0 itr_src0 itr_tgt0 IH)
  | gsim_chooseL ps' pt' ps0 X ktr_src0 itr_tgt0 x H IH =>
      exact SIM ps' pt' _ _ (gsim_def.gsim_chooseL ps' pt' ps0 X ktr_src0 itr_tgt0 x IH)
  | gsim_chooseR ps' pt' pt0 X itr_src0 ktr_tgt0 H IH =>
      exact SIM ps' pt' _ _ (gsim_def.gsim_chooseR ps' pt' pt0 X itr_src0 ktr_tgt0 IH)
  | gsim_takeL ps' pt' ps0 X ktr_src0 itr_tgt0 H IH =>
      exact SIM ps' pt' _ _ (gsim_def.gsim_takeL ps' pt' ps0 X ktr_src0 itr_tgt0 IH)
  | gsim_takeR ps' pt' pt0 X itr_src0 ktr_tgt0 x H IH =>
      exact SIM ps' pt' _ _ (gsim_def.gsim_takeR ps' pt' pt0 X itr_src0 ktr_tgt0 x IH)
  | gsim_progress ps' pt' ps0 pt0 itr_src itr_tgt H DECS DECT =>
      exact SIM ps' pt' _ _ (gsim_def.gsim_progress ps' pt' ps0 pt0 itr_src itr_tgt H DECS DECT)

@[rocq_alias gsim]
def gsim.{g,r0,r1} : GSimRel.{g,r0,r1} :=
  paco7 _gsim Bot7

@[paco, rocq_alias gsim_mon]
theorem gsim_mon : monotone7 (@_gsim.{g,r0,r1}) := by
  intro R0 R1 RR ps pt isrc itgt r r' PR LE
  refine gsim_tarski (gsim := r) RR (_gsim r' RR) ?_ ps pt isrc itgt PR
  intro ps pt isrc itgt STEP
  exact _gsim._gsim_intro (gsim_def_mon (gsim := r) (gsim' := r')
    (P := _gsim r' RR) (P' := _gsim r' RR) LE (fun _ _ _ _ h => h)
    ps pt isrc itgt STEP)

@[rocq_alias gsim_ind]
theorem gsim_ind
    {R0 : Type r0} {R1 : Type r1} (RR : R0 → R1 → Prop)
    (P :
      smj → smj →
        itree coreE.{g} R0 →
        itree coreE.{g} R1 → Prop)
    (SIM :
      @gsim_def.{g,r0,r1} gsim R0 R1 RR
        ((gsim R0 R1 RR) ∩₄ P) <4= P) :
    gsim R0 R1 RR <4= P := by
  intro ps pt isrc itgt PR
  let GP :
      smj → smj →
        itree coreE.{g} R0 →
        itree coreE.{g} R1 → Prop :=
    fun ps pt isrc itgt => gsim R0 R1 RR ps pt isrc itgt ∧ P ps pt isrc itgt
  have PR_unf :
      _gsim (upaco7 (@_gsim.{g,r0,r1}) Bot7) RR ps pt isrc itgt :=
    paco7_unfold (@_gsim.{g,r0,r1}) gsim_mon Bot7 R0 R1 RR ps pt isrc itgt PR
  have PR_g : _gsim gsim RR ps pt isrc itgt :=
    gsim_mon R0 R1 RR ps pt isrc itgt
      (upaco7 (@_gsim.{g,r0,r1}) Bot7) gsim PR_unf
      (by
        intro R0 R1 RR ps pt isrc itgt H
        cases H with
        | inl HP => exact HP
        | inr HB => cases HB)
  have SIM' : @gsim_def.{g,r0,r1} gsim R0 R1 RR GP <4= GP := by
    intro ps pt isrc itgt STEP
    constructor
    · apply paco7_fold (@_gsim.{g,r0,r1}) Bot7
      exact _gsim._gsim_intro
        (gsim_def_mon (gsim := gsim) (gsim' := upaco7 (@_gsim.{g,r0,r1}) Bot7)
          (P := GP) (P' := _gsim (upaco7 (@_gsim.{g,r0,r1}) Bot7) RR)
          (by
            intro R0 R1 RR ps pt isrc itgt H
            exact Or.inl H)
          (by
            intro ps pt isrc itgt H
            exact paco7_unfold (@_gsim.{g,r0,r1}) gsim_mon Bot7
              R0 R1 RR ps pt isrc itgt H.1)
          ps pt isrc itgt STEP)
    · exact SIM ps pt isrc itgt STEP
  exact (gsim_tarski (gsim := gsim) RR GP SIM' ps pt isrc itgt PR_g).2

@[rocq_alias gsim_indC]
def gsim_indC.{g,r0,r1} (gsim : GSimRel.{g,r0,r1}) : GSimRel.{g,r0,r1} :=
  fun R0 R1 RR ps pt isrc itgt =>
    @gsim_def.{g,r0,r1} Bot7 R0 R1 RR (gsim R0 R1 RR) ps pt isrc itgt

@[paco, rocq_alias gsim_indC_mon]
theorem gsim_indC_mon : monotone7 (@gsim_indC.{g,r0,r1}) := by
  intro R0 R1 RR ps pt isrc itgt r r' PR LE
  exact gsim_def_mon (gsim := (Bot7 : GSimRel.{g,r0,r1})) (gsim' := Bot7)
    (P := r R0 R1 RR) (P' := r' R0 R1 RR)
    (fun _ _ _ _ _ _ _ h => h)
    (fun ps pt isrc itgt h => LE R0 R1 RR ps pt isrc itgt h)
    ps pt isrc itgt PR

private theorem gsim_indC_wrespectful :
    wrespectful7 (@_gsim.{g,r0,r1}) (@gsim_indC.{g,r0,r1}) := by
  constructor
  · exact gsim_indC_mon
  · intro l r LE GF R0 R1 RR ps pt isrc itgt PR
    exact _gsim._gsim_intro
      (gsim_def_mon
        (gsim := (Bot7 : GSimRel.{g,r0,r1}))
        (gsim' := rclo7 (@gsim_indC.{g,r0,r1}) r)
        (P := l R0 R1 RR)
        (P' := _gsim (rclo7 (@gsim_indC.{g,r0,r1}) r) RR)
        (fun _ _ _ _ _ _ _ h => False.elim h)
        (by
          intro ps pt isrc itgt H
          exact gsim_mon R0 R1 RR ps pt isrc itgt r
            (rclo7 (@gsim_indC.{g,r0,r1}) r)
            (GF R0 R1 RR ps pt isrc itgt H)
            (fun R0 R1 RR ps pt isrc itgt Hr => rclo7.base Hr))
        ps pt isrc itgt PR)

@[rocq_alias gsim_indC_spec]
theorem gsim_indC_spec :
    @gsim_indC.{g,r0,r1} <8= gupaco7 (@_gsim.{g,r0,r1}) (cpn7 (@_gsim.{g,r0,r1})) := by
  exact wrespect7_uclo (@_gsim.{g,r0,r1}) (@gsim_indC.{g,r0,r1})
    gsim_mon gsim_indC_wrespectful

@[rocq_alias flagC]
inductive flagC.{g,r0,r1} (r : GSimRel.{g,r0,r1}) : GSimRel.{g,r0,r1} where
  | flagC_intro (ps0 ps1 pt0 pt1 : smj)
      {R0 : Type r0} {R1 : Type r1} (RR : R0 → R1 → Prop)
      (itr_src : itree coreE.{g} R0)
      (itr_tgt : itree coreE.{g} R1)
      (SRC : smj_le ps0 ps1)
      (TGT : smj_le pt0 pt1)
      (SIM : r R0 R1 RR ps0 pt0 itr_src itr_tgt) :
      flagC r R0 R1 RR ps1 pt1 itr_src itr_tgt

@[paco, rocq_alias flagC_mon]
theorem flagC_mon {r1 r2 : GSimRel.{g,r0,r1}} (LE : r1 <7= r2) :
    @flagC.{g,r0,r1} r1 <7= @flagC.{g,r0,r1} r2 := by
  intro R0 R1 RR ps pt isrc itgt PR
  cases PR with
  | flagC_intro ps0 _ pt0x _ =>
      rename_i srcLe tgtLe sim0
      exact flagC.flagC_intro ps0 ps pt0x pt RR isrc itgt srcLe tgtLe
        (LE R0 R1 RR ps0 pt0x isrc itgt sim0)

@[rocq_alias gsim_flag]
theorem gsim_flag
    {r : GSimRel.{g,r0,r1}}
    {R0 : Type r0} {R1 : Type r1} {RR : R0 → R1 → Prop}
    {itr_src : itree coreE.{g} R0}
    {itr_tgt : itree coreE.{g} R1}
    {ps0 pt0 ps1 pt1 : smj}
    (SIM : @_gsim.{g,r0,r1} r R0 R1 RR ps0 pt0 itr_src itr_tgt)
    (SRC : smj_le ps0 ps1)
    (TGT : smj_le pt0 pt1) :
    @_gsim.{g,r0,r1} r R0 R1 RR ps1 pt1 itr_src itr_tgt := by
  let P :
      smj → smj →
        itree coreE.{g} R0 →
        itree coreE.{g} R1 → Prop :=
    fun ps pt isrc itgt =>
      ∀ ps1 pt1, smj_le ps ps1 → smj_le pt pt1 →
        _gsim r RR ps1 pt1 isrc itgt
  have STEP : @gsim_def.{g,r0,r1} r R0 R1 RR P <4= P := by
    intro ps pt isrc itgt PR ps1 pt1 SRC TGT
    cases PR with
    | gsim_ret r_src r_tgt SIM =>
        exact _gsim.gsim_ret ps1 pt1 r_src r_tgt SIM
    | gsim_io ps0 pt0 O I ktr_src0 ktr_tgt0 fn varg SIM =>
        exact _gsim.gsim_io ps1 pt1 ps0 pt0 O I ktr_src0 ktr_tgt0 fn varg
          (fun x_src x_tgt EQ =>
            SIM x_src x_tgt EQ ps0 pt0 (smj_le_refl ps0) (smj_le_refl pt0))
    | gsim_tauL ps0 itr_src0 itr_tgt0 SIM =>
        exact _gsim.gsim_tauL ps1 pt1 ps0 itr_src0 itgt
          (SIM ps0 pt1 (smj_le_refl ps0) TGT)
    | gsim_tauR pt0 itr_src0 itr_tgt0 SIM =>
        exact _gsim.gsim_tauR ps1 pt1 pt0 isrc itr_tgt0
          (SIM ps1 pt0 SRC (smj_le_refl pt0))
    | gsim_chooseL ps0 X ktr_src0 itr_tgt0 x SIM =>
        exact _gsim.gsim_chooseL ps1 pt1 ps0 X ktr_src0 itgt x
          (SIM ps0 pt1 (smj_le_refl ps0) TGT)
    | gsim_chooseR pt0 X itr_src0 ktr_tgt0 SIM =>
        exact _gsim.gsim_chooseR ps1 pt1 pt0 X isrc ktr_tgt0
          (fun x => SIM x ps1 pt0 SRC (smj_le_refl pt0))
    | gsim_takeL ps0 X ktr_src0 itr_tgt0 SIM =>
        exact _gsim.gsim_takeL ps1 pt1 ps0 X ktr_src0 itgt
          (fun x => SIM x ps0 pt1 (smj_le_refl ps0) TGT)
    | gsim_takeR pt0 X itr_src0 ktr_tgt0 x SIM =>
        exact _gsim.gsim_takeR ps1 pt1 pt0 X isrc ktr_tgt0 x
          (SIM ps1 pt0 SRC (smj_le_refl pt0))
    | gsim_progress ps0 pt0 itr_src itr_tgt SIM DECS DECT =>
        exact _gsim.gsim_progress ps1 pt1 ps0 pt0 isrc itgt SIM
          (smj_ltb_le_trans DECS SRC)
          (smj_ltb_le_trans DECT TGT)
  exact (gsim_tarski (gsim := r) RR P STEP ps0 pt0 itr_src itr_tgt SIM)
    ps1 pt1 SRC TGT

@[rocq_alias flagC_wrespectful]
theorem flagC_wrespectful :
    wrespectful7 (@_gsim.{g,r0,r1}) (@flagC.{g,r0,r1}) := by
  constructor
  · intro R0 R1 RR ps pt isrc itgt r r' PR LE
    exact flagC_mon LE R0 R1 RR ps pt isrc itgt PR
  · intro l r LE GF R0 R1 RR ps pt isrc itgt PR
    cases PR with
    | flagC_intro ps0 _ pt0x _ =>
        rename_i srcLe tgtLe sim0
        have BASE : _gsim r RR ps0 pt0x isrc itgt :=
          GF R0 R1 RR ps0 pt0x isrc itgt sim0
        have RAISED : _gsim r RR ps pt isrc itgt :=
          gsim_flag BASE srcLe tgtLe
        exact gsim_mon R0 R1 RR ps pt isrc itgt r
          (rclo7 (@flagC.{g,r0,r1}) r) RAISED
          (fun R0 R1 RR ps pt isrc itgt H => rclo7.base H)

@[rocq_alias flagC_spec]
theorem flagC_spec :
    @flagC.{g,r0,r1} <8= gupaco7 (@_gsim.{g,r0,r1}) (cpn7 (@_gsim.{g,r0,r1})) := by
  exact wrespect7_uclo (@_gsim.{g,r0,r1}) (@flagC.{g,r0,r1})
    gsim_mon flagC_wrespectful

@[rocq_alias bindR]
inductive bindR.{g,r0,r1} (r s : GSimRel.{g,r0,r1}) : GSimRel.{g,r0,r1} where
  | bindR_intro (ps pt : smj)
      {R0 : Type r0} {R1 : Type r1} (RR : R0 → R1 → Prop)
      (i_src : itree coreE.{g} R0)
      (i_tgt : itree coreE.{g} R1)
      (SIM : r R0 R1 RR ps pt i_src i_tgt)
      {S0 : Type r0} {S1 : Type r1} (SS : S0 → S1 → Prop)
      (k_src : R0 → itree coreE.{g} S0)
      (k_tgt : R1 → itree coreE.{g} S1)
      (SIMK : ∀ vret_src vret_tgt, RR vret_src vret_tgt →
        s S0 S1 SS smj_bot smj_bot (k_src vret_src) (k_tgt vret_tgt)) :
      bindR r s S0 S1 SS ps pt (ITree.bind i_src k_src) (ITree.bind i_tgt k_tgt)

@[rocq_alias bindR_mon]
theorem bindR_mon
    {r1 r2 s1 s2 : GSimRel.{g,r0,r1}}
    (LEr : r1 <7= r2) (LEs : s1 <7= s2) :
    @bindR.{g,r0,r1} r1 s1 <7= @bindR.{g,r0,r1} r2 s2 := by
  intro S0 S1 SS ps pt isrc itgt PR
  cases PR with
  | bindR_intro ps' pt' RR i_src i_tgt SIM SS' k_src k_tgt SIMK =>
      exact bindR.bindR_intro ps pt RR i_src i_tgt
        (LEr _ _ _ _ _ _ _ SIM) SS k_src k_tgt
        (fun vret_src vret_tgt H =>
          LEs _ _ _ _ _ _ _ (SIMK vret_src vret_tgt H))

@[rocq_alias bindC]
def bindC.{g,r0,r1} (r : GSimRel.{g,r0,r1}) : GSimRel.{g,r0,r1} :=
  bindR r r

@[rocq_alias bindC_wrespectful]
theorem bindC_wrespectful :
    wrespectful7 (@_gsim.{g,r0,r1}) (@bindC.{g,r0,r1}) := by
  constructor
  · intro S0 S1 SS ps pt isrc itgt r r' PR LE
    exact bindR_mon LE LE S0 S1 SS ps pt isrc itgt PR
  · intro l r LE GF S0 S1 SS ps pt isrc itgt PR
    cases PR with
    | bindR_intro ps' pt' RR i_src i_tgt SIM SS' k_src k_tgt SIMK =>
        let P :
            smj → smj →
              itree coreE.{g} _ →
              itree coreE.{g} _ → Prop :=
          fun ps pt i_src i_tgt =>
            _gsim (rclo7 (@bindC.{g,r0,r1}) r) SS ps pt
              (ITree.bind i_src k_src) (ITree.bind i_tgt k_tgt)
        have SIM0 : _gsim r RR ps pt i_src i_tgt :=
          GF _ _ RR ps pt i_src i_tgt SIM
        have STEP : @gsim_def.{g,r0,r1} r _ _ RR P <4= P := by
          intro ps pt i_src0 i_tgt0 STEP
          cases STEP with
          | gsim_ret r_src r_tgt H =>
              dsimp [P]
              rw [itreeS.bind_ret_l, itreeS.bind_ret_l]
              have K0 : _gsim r SS smj_bot smj_bot
                  (k_src r_src) (k_tgt r_tgt) :=
                GF _ _ SS smj_bot smj_bot (k_src r_src) (k_tgt r_tgt)
                  (SIMK r_src r_tgt H)
              have K1 : _gsim (rclo7 (@bindC.{g,r0,r1}) r) SS smj_bot smj_bot
                  (k_src r_src) (k_tgt r_tgt) :=
                gsim_mon _ _ SS smj_bot smj_bot (k_src r_src) (k_tgt r_tgt)
                  r (rclo7 (@bindC.{g,r0,r1}) r) K0
                  (fun R0 R1 RR ps pt isrc itgt H => rclo7.base H)
              exact gsim_flag K1 (smj_le_bot ps) (smj_le_bot pt)
          | gsim_io ps0 pt0 O I ktr_src0 ktr_tgt0 fn varg SIM =>
              dsimp [P]
              rw [itreeS.bind_bind, itreeS.bind_bind]
              exact _gsim.gsim_io ps pt ps0 pt0 O I
                (fun x => ITree.bind (ktr_src0 x) k_src)
                (fun x => ITree.bind (ktr_tgt0 x) k_tgt)
                fn varg SIM
          | gsim_tauL ps0 i_src0' i_tgt0' SIM =>
              dsimp [P]
              rw [itreeS.bind_tau]
              exact _gsim.gsim_tauL ps pt ps0
                (ITree.bind i_src0' k_src) (ITree.bind i_tgt0 k_tgt) SIM
          | gsim_tauR pt0 i_src0' i_tgt0' SIM =>
              dsimp [P]
              rw [itreeS.bind_tau]
              exact _gsim.gsim_tauR ps pt pt0
                (ITree.bind i_src0 k_src) (ITree.bind i_tgt0' k_tgt) SIM
          | gsim_chooseL ps0 X ktr_src0 i_tgt0' x SIM =>
              dsimp [P]
              rw [itreeS.bind_bind]
              exact _gsim.gsim_chooseL ps pt ps0 X
                (fun y => ITree.bind (ktr_src0 y) k_src)
                (ITree.bind i_tgt0 k_tgt) x SIM
          | gsim_chooseR pt0 X i_src0' ktr_tgt0 SIM =>
              dsimp [P]
              rw [itreeS.bind_bind]
              exact _gsim.gsim_chooseR ps pt pt0 X
                (ITree.bind i_src0 k_src)
                (fun y => ITree.bind (ktr_tgt0 y) k_tgt) SIM
          | gsim_takeL ps0 X ktr_src0 i_tgt0' SIM =>
              dsimp [P]
              rw [itreeS.bind_bind]
              exact _gsim.gsim_takeL ps pt ps0 X
                (fun y => ITree.bind (ktr_src0 y) k_src)
                (ITree.bind i_tgt0 k_tgt) SIM
          | gsim_takeR pt0 X i_src0' ktr_tgt0 x SIM =>
              dsimp [P]
              rw [itreeS.bind_bind]
              exact _gsim.gsim_takeR ps pt pt0 X
                (ITree.bind i_src0 k_src)
                (fun y => ITree.bind (ktr_tgt0 y) k_tgt) x SIM
          | gsim_progress ps0 pt0 i_src0' i_tgt0' SIM DECS DECT =>
              dsimp [P]
              exact _gsim.gsim_progress ps pt ps0 pt0
                (ITree.bind i_src0 k_src) (ITree.bind i_tgt0 k_tgt)
                (rclo7_clo_base (@bindC.{g,r0,r1}) r _ _ _ _ _ _ _
                  (bindR.bindR_intro ps0 pt0 RR i_src0 i_tgt0 SIM SS k_src k_tgt
                    (fun vret_src vret_tgt H =>
                      LE _ _ SS smj_bot smj_bot (k_src vret_src) (k_tgt vret_tgt)
                        (SIMK vret_src vret_tgt H))))
                DECS DECT
        exact gsim_tarski (gsim := r) RR P STEP ps pt i_src i_tgt SIM0

@[rocq_alias bindC_spec]
theorem bindC_spec :
    @bindC.{g,r0,r1} <8= gupaco7 (@_gsim.{g,r0,r1}) (cpn7 (@_gsim.{g,r0,r1})) := by
  exact wrespect7_uclo (@_gsim.{g,r0,r1}) (@bindC.{g,r0,r1})
    gsim_mon bindC_wrespectful

end CRIS
