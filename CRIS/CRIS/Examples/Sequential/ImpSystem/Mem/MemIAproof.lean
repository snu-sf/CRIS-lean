/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.ImpSystem.Mem.MemA
public import CRIS.Examples.Sequential.ImpSystem.Mem.MemI
public import CRIS.Simulations.CtxRefine.MainAdequacy
public import CRIS.Simulations.MSim.TacticsInit
public import CRIS.Simulations.MSim.SimNotations
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Memory concrete-to-abstract proof

Lean port of `sequential/imp_system/mem/MemIAproof.v`.
-/

namespace CRIS

open itreeS
open Iris hiding Qp DFrac Agree
open Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false

noncomputable section

section RA

universe g

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} [α : GAT.t.{g+2}]
variable [β : GATIntp.t (iProp «Σ») α] {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [memGS «Σ»]

@[rocq_alias mem_wf]
def mem_wf (m : Mem.t.{g+1}) : Prop :=
  ∀ b ofs v, m.cnts b ofs = some v → b < m.nb

@[rocq_alias sim_mem]
def sim_mem (mem_s : _memRA.{g+1}) (mem_t : Mem.t.{g+1}) : Prop :=
  ∀ b ofs,
    (mem_s b ofs = none ∧ mem_t.cnts b ofs = none) ∨
    (∃ v : val.{g+1},
      mem_s b ofs = some (DFracAgree.mk (DFrac.own (1 : Qp)) v) ∧
      mem_t.cnts b ofs = some v)

@[rocq_alias mem_ra_upd]
def mem_ra_upd (mem : _memRA.{g+1}) (b : mblock) (ofs : ptrofs)
    (r : Option frac_valO.{g+1}) : _memRA.{g+1} :=
  fun b0 ofs0 => if b = b0 ∧ ofs = ofs0 then r else mem b0 ofs0

@[rocq_alias split_points_to_r]
theorem split_points_to_r (blk : mblock) (ofs : ptrofs) (q : DFrac Qp)
    (a : val.{g+1}) (l : List val.{g+1}) :
    _points_to_r (blk, ofs) q (a :: l) =
      _points_to_r (blk, ofs) q [a] •
        _points_to_r (blk, ofs + 1) q l := by
  funext b o
  unfold ptrofs at *
  by_cases hb : b = blk
  · subst b
    by_cases ho : o = ofs
    · subst o
      simp [_points_to_r, Iris.Option.op_none_right_id]
    · by_cases htail : ofs + 1 ≤ o ∧ o < ofs + 1 + Int.ofNat l.length
      · rcases htail with ⟨htlo, hthi⟩
        have hfull : ofs ≤ o ∧ o < ofs + (↑l.length + 1) := by
          constructor
          · omega
          · simpa [add_comm, add_left_comm] using hthi
        simp [_points_to_r, hfull, htlo]
        have hidx : Int.toNat (o - ofs) =
            Nat.succ (Int.toNat (o - (ofs + 1))) := by
          apply Iris.Std.Nat2Z.inj
          rw [Int.toNat_of_nonneg (by omega : 0 ≤ o - ofs)]
          simp [Int.toNat_of_nonneg (by omega : 0 ≤ o - (ofs + 1))]
          omega
        rw [hidx]
        simp [Iris.Option.op_none_left_id]
        · intro hge
          have hge' : ofs + 1 + Int.ofNat l.length ≤ o := by
            simpa [Int.ofNat_eq_natCast] using hge
          omega
      · have hnone1 : ¬ (ofs ≤ o ∧ o < ofs + (↑l.length + 1)) := by
          intro hfull
          apply htail
          rcases hfull with ⟨hflo, hfhi⟩
          constructor
          · rw [Int.add_one_le_iff]
            omega
          · simpa [Int.ofNat_eq_natCast, add_assoc, add_comm, add_left_comm] using hfhi
        have hnone2 : ¬ (ofs ≤ o ∧ o < ofs + 1) := by omega
        simp [_points_to_r, hnone1, hnone2, Iris.Option.op_none_left_id]
        · intro htlo hthi
          exfalso
          apply htail
          constructor
          · exact htlo
          · simpa [Int.ofNat_eq_natCast] using hthi
  · simp [_points_to_r, hb, Iris.Option.op_none_left_id]

@[rocq_alias points_to_singleton]
theorem points_to_singleton (blk : mblock) (ofs : ptrofs) (q : DFrac Qp)
    (a : val.{g+1}) :
    _points_to_r (blk, ofs) q [a] =
      discreteFunSingleton blk
        (discreteFunSingleton ofs (some (DFracAgree.mk q a))) := by
  funext b o
  unfold ptrofs at *
  by_cases hb : b = blk
  · subst b
    by_cases ho : o = ofs
    · subst o
      simp [_points_to_r, discreteFunSingleton, discreteFunInsert]
    · have hnot : ¬ (ofs ≤ o ∧ o < ofs + 1) := by omega
      have hof : ofs ≠ o := by
        intro h
        exact ho h.symm
      simp [_points_to_r, discreteFunSingleton, discreteFunInsert, hnot, hof]
      rfl
  · have hblk : blk ≠ b := by
      intro h
      exact hb h.symm
    simp [_points_to_r, discreteFunSingleton, discreteFunInsert, hb, hblk]
    rfl

@[rocq_alias points_to_transform]
theorem points_to_transform (blk : mblock) (ofs : ptrofs) (q : Qp)
    (l : List val.{g+1}) :
    own (memGS.mem_name «Σ»)
        (ULift.up (Discrete.Auth.frag (F := Iris.Discrete.PNat)
          (_points_to_r (blk, ofs) (DFrac.own q) l)) : memRA.{g+1}) ⊢
      iprop([∗list] i ↦ v ∈ l,
        mem_points_to_singleton («Σ» := «Σ»)
          (blk, ofs + Int.ofNat i) (DFrac.own q) v) := by
  induction l generalizing ofs with
  | nil =>
      exact Affine.affine
  | cons a l ih =>
      rw [split_points_to_r]
      rw [Discrete.Auth.frag_op]
      rw [show
        (ULift.up
            ((Discrete.Auth.frag (F := Iris.Discrete.PNat)
                (_points_to_r (blk, ofs) (DFrac.own q) [a]) : MemInnerRA.{g+1}) •
              Discrete.Auth.frag (F := Iris.Discrete.PNat)
                (_points_to_r (blk, ofs + 1) (DFrac.own q) l)) : memRA.{g+1}) =
          (ULift.up (Discrete.Auth.frag (F := Iris.Discrete.PNat)
              (_points_to_r (blk, ofs) (DFrac.own q) [a])) : memRA.{g+1}) •
            ULift.up (Discrete.Auth.frag (F := Iris.Discrete.PNat)
              (_points_to_r (blk, ofs + 1) (DFrac.own q) l)) by rfl]
      rw [own_op]
      refine BI.sep_mono ?_ ?_
      · rw [points_to_singleton]
        simp [mem_points_to_singleton, mem_points_to_singleton_r]
      · refine BIBase.Entails.trans (ih (ofs + 1)) ?_
        apply Iris.BI.BigSepL.bigSepL_mono_of_forall
        intro k v
        rw [show ofs + 1 + Int.ofNat k = ofs + Int.ofNat (k + 1) by
          simp [Int.ofNat_eq_natCast, add_comm, add_left_comm]]

@[rocq_alias to_frac_agree_inv]
theorem to_frac_agree_inv {A : Type u} (q : DFrac Qp) (v : A)
    (f : DFracAgree.DFracAgreeR Qp A)
    (EQ : DFracAgree.mk q v = f) :
    f.1 = q ∧ f.2 = Agree.toAgree v := by
  subst f
  simp [Discrete.DFracAgree.mk]

@[rocq_alias to_frac_full_valid_inv]
theorem to_frac_full_valid_inv {A : Type u}
    (c : Option (DFracAgree.DFracAgreeR Qp A)) (v : A)
    (VALID : ✓ (some (DFracAgree.mk (DFrac.own (1 : Qp)) v) • c)) :
    c = none := by
  cases c with
  | none => rfl
  | some f =>
      exfalso
      change ✓ (DFracAgree.mk (DFrac.own (1 : Qp)) v • f) at VALID
      exact Discrete.CMRA.exclusive_l
        (x := DFracAgree.mk (DFrac.own (1 : Qp)) v) f VALID

private theorem mem_ra_lookup_of_included (mem_s : _memRA.{g+1})
    (mem_t : Mem.t.{g+1}) (b : mblock) (ofs : ptrofs) (q : Qp)
    (v : val.{g+1}) (SIM : sim_mem mem_s mem_t)
    (hcell : (some (DFracAgree.mk (DFrac.own q) v) :
      Option frac_valO.{g+1}) ≼ mem_s b ofs) :
    mem_s b ofs =
        some (DFracAgree.mk (DFrac.own (1 : Qp)) v) ∧
      mem_t.cnts b ofs = some v := by
  rcases SIM b ofs with ⟨hmem, _htgt⟩ | ⟨v0, hmem, htgt⟩
  · rw [hmem] at hcell
    rcases hcell with ⟨z, hz⟩
    cases z <;> cases hz
  · have hvv : v = v0 := by
      have hs := (Iris.Discrete.GMap.Some_included.mp (by simpa [hmem] using hcell))
      rcases hs with heq | hincl
      · have hsnd := congrArg Prod.snd heq
        exact Agree.toAgree_inj hsnd
      · exact (DFracAgree.included.mp hincl).2
    subst v0
    exact ⟨hmem, htgt⟩

private theorem mem_ra_lookup_two (mem_s : _memRA.{g+1})
    (mem_t : Mem.t.{g+1}) (b0 : mblock) (ofs0 : ptrofs) (q0 : Qp)
    (v0 : val.{g+1}) (b1 : mblock) (ofs1 : ptrofs) (q1 : Qp)
    (v1 : val.{g+1}) (SIM : sim_mem mem_s mem_t) :
    iprop(own (memGS.mem_name «Σ»)
        (ULift.up
          (Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat)) mem_s) :
            memRA.{g+1}) ∗
      mem_points_to_singleton («Σ» := «Σ») (b0, ofs0)
        (DFrac.own q0) v0 ∗
      mem_points_to_singleton («Σ» := «Σ») (b1, ofs1)
        (DFrac.own q1) v1) ⊢
    iprop(⌜mem_t.cnts b0 ofs0 = some v0 ∧
      mem_t.cnts b1 ofs1 = some v1⌝) := by
  let r0 : _memRA.{g+1} :=
    discreteFunSingleton b0 (discreteFunSingleton ofs0
      (some (DFracAgree.mk (DFrac.own q0) v0)))
  let r1 : _memRA.{g+1} :=
    discreteFunSingleton b1 (discreteFunSingleton ofs1
      (some (DFracAgree.mk (DFrac.own q1) v1)))
  unfold mem_points_to_singleton mem_points_to_singleton_r
  change iprop(own (memGS.mem_name «Σ»)
        (ULift.up
          (Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat)) mem_s) :
            memRA.{g+1}) ∗
      own (memGS.mem_name «Σ»)
        (ULift.up (Discrete.Auth.frag (F := Iris.Discrete.PNat) r0) : memRA.{g+1}) ∗
      own (memGS.mem_name «Σ»)
        (ULift.up (Discrete.Auth.frag (F := Iris.Discrete.PNat) r1) : memRA.{g+1})) ⊢
    iprop(⌜mem_t.cnts b0 ofs0 = some v0 ∧
      mem_t.cnts b1 ofs1 = some v1⌝)
  refine BIBase.Entails.trans sep_assoc.2 ?_
  refine BIBase.Entails.trans
    (own_valid_3 (memGS.mem_name «Σ»)
      (ULift.up
        (Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat)) mem_s) :
          memRA.{g+1})
      (ULift.up (Discrete.Auth.frag (F := Iris.Discrete.PNat) r0) : memRA.{g+1})
      (ULift.up (Discrete.Auth.frag (F := Iris.Discrete.PNat) r1) : memRA.{g+1})) ?_
  apply pure_mono
  intro hvalid
  have hvalidAuth : ✓
      ((Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat)) mem_s :
          MemInnerRA.{g+1}) •
        Discrete.Auth.frag (F := Iris.Discrete.PNat) (r0 • r1)) := by
    change ✓ (((Discrete.Auth.auth (F := Iris.Discrete.PNat)
      (DFrac.own (1 : Iris.Discrete.PNat)) mem_s : MemInnerRA.{g+1}) •
      (Discrete.Auth.frag (F := Iris.Discrete.PNat) r0 : MemInnerRA.{g+1})) •
      (Discrete.Auth.frag (F := Iris.Discrete.PNat) r1 : MemInnerRA.{g+1})) at hvalid
    simpa [Discrete.Auth.frag_op, Discrete.CMRA.assoc] using hvalid
  have hvalid' := (Discrete.Auth.both_dfrac_valid_discrete (F := Iris.Discrete.PNat)
    (A := _memRA.{g+1}) (dq := DFrac.own (1 : Iris.Discrete.PNat))
    (a := mem_s) (b := r0 • r1)).mp hvalidAuth
  rcases hvalid' with ⟨_, hinc, _⟩
  have hinc0 : r0 ≼ mem_s :=
    Discrete.CMRA.Included.trans (Discrete.CMRA.inc_op_left r0 r1) hinc
  have hinc1 : r1 ≼ mem_s :=
    Discrete.CMRA.Included.trans (Discrete.CMRA.inc_op_right r0 r1) hinc
  have hcell0 : (some (DFracAgree.mk (DFrac.own q0) v0) :
      Option frac_valO.{g+1}) ≼ mem_s b0 ofs0 := by
    rcases hinc0 with ⟨frame, hframe⟩
    refine ⟨frame b0 ofs0, ?_⟩
    have hb := congrFun hframe b0
    have hofs := congrFun hb ofs0
    simpa [r0, discreteFunSingleton] using hofs
  have hcell1 : (some (DFracAgree.mk (DFrac.own q1) v1) :
      Option frac_valO.{g+1}) ≼ mem_s b1 ofs1 := by
    rcases hinc1 with ⟨frame, hframe⟩
    refine ⟨frame b1 ofs1, ?_⟩
    have hb := congrFun hframe b1
    have hofs := congrFun hb ofs1
    simpa [r1, discreteFunSingleton] using hofs
  exact ⟨(mem_ra_lookup_of_included mem_s mem_t b0 ofs0 q0 v0 SIM hcell0).2,
    (mem_ra_lookup_of_included mem_s mem_t b1 ofs1 q1 v1 SIM hcell1).2⟩

omit α in
private theorem mem_ra_alloc_valid (mem_src : _memRA.{g+1})
    (mem_tgt : Mem.t.{g+1}) (blk : mblock) (sz pad : Nat)
    (SIM : sim_mem mem_src mem_tgt)
    (BLK : blk = mem_tgt.nb + pad)
    (WF : mem_wf mem_tgt) :
    ✓ mem_src →
      ✓ (_points_to_r (blk, (0 : ptrofs)) (DFrac.own (F := Qp) (1 : Qp))
          (List.replicate sz (Vundef : val.{g+1})) • mem_src) := by
  intro hmem b ofs
  change ✓
    (((_points_to_r (blk, (0 : ptrofs)) (DFrac.own (F := Qp) (1 : Qp))
      (List.replicate sz (Vundef : val.{g+1})) b ofs : Option frac_valO.{g+1}) •
      (mem_src b ofs : Option frac_valO.{g+1})) : Option frac_valO.{g+1})
  by_cases hcase :
      b = blk ∧ (0 : Int) ≤ ofs ∧
        ofs < 0 + Int.ofNat sz
  · rcases hcase with ⟨hb, hofs_lo, hofs_hi⟩
    subst b
    have hofs_hi' : ofs < Int.ofNat sz := by
      simpa using hofs_hi
    have hidx : Int.toNat ofs < sz := by
      rw [Iris.Std.Nat2Z.inj_lt]
      simpa [Int.toNat_of_nonneg hofs_lo] using hofs_hi'
    have hlookup :
        (List.replicate sz (Vundef : val.{g+1}))[Int.toNat (ofs - 0)]? =
          some (Vundef : val.{g+1}) := by
      simpa [sub_zero] using
        (Iris.Std.List.lookup_replicate_2 (x := (Vundef : val.{g+1})) hidx)
    have htgt_none : mem_tgt.cnts blk ofs = none := by
      cases hcnt : mem_tgt.cnts blk ofs with
      | none => rfl
      | some v =>
          have hb_lt := WF blk ofs v hcnt
          rw [BLK] at hb_lt
          have hle : mem_tgt.nb ≤ mem_tgt.nb + pad := Nat.le_add_right _ _
          exact (Nat.lt_irrefl mem_tgt.nb (Nat.lt_of_le_of_lt hle hb_lt)).elim
    have hsrc_none : mem_src blk ofs = none := by
      rcases SIM blk ofs with ⟨hsrc, _⟩ | ⟨v, _, htgt⟩
      · exact hsrc
      · rw [htgt_none] at htgt
        cases htgt
    have hvalid :
        ✓ (some (DFracAgree.mk (F := Qp) (A := valO.{g+1})
            (DFrac.own (F := Qp) (1 : Qp))
            (Vundef : val.{g+1})) :
          Option frac_valO.{g+1}) := by
      exact ⟨Discrete.DFrac.valid_own_one, Iris.Agree.toAgree_valid⟩
    have hpt :
        _points_to_r (blk, (0 : ptrofs)) (DFrac.own (F := Qp) (1 : Qp))
          (List.replicate sz (Vundef : val.{g+1})) blk ofs =
        (some (DFracAgree.mk (F := Qp) (A := valO.{g+1})
            (DFrac.own (F := Qp) (1 : Qp))
            (Vundef : val.{g+1})) :
          Option frac_valO.{g+1}) := by
      simp [_points_to_r, hofs_lo]
      refine ⟨?_, ?_⟩
      · simpa using hofs_hi
      · have hlookup' :
            (List.replicate sz (Vundef : val.{g+1}))[Int.toNat ofs]? =
              some (Vundef : val.{g+1}) := by
          simpa [sub_zero] using hlookup
        simp [hlookup']
    simpa [hpt, hsrc_none, Iris.Option.op_none_right_id] using hvalid
  · have hpts :
        _points_to_r (blk, (0 : ptrofs)) (DFrac.own (F := Qp) (1 : Qp))
          (List.replicate sz (Vundef : val.{g+1})) b ofs = none := by
      simp [_points_to_r]
      intro hb hlo hhi
      exfalso
      apply hcase
      exact ⟨hb, hlo, by simpa using hhi⟩
    rw [hpts]
    simpa [Iris.Option.op_none_left_id] using hmem b ofs

private theorem mem_ra_alloc_update (mem_src : _memRA.{g+1})
    (mem_tgt : Mem.t.{g+1}) (blk : mblock) (sz pad : Nat)
    (SIM : sim_mem mem_src mem_tgt)
    (BLK : blk = mem_tgt.nb + pad)
    (WF : mem_wf mem_tgt) :
    (mem_src, Discrete.CMRA.unit) ~l~>₀
      (mem_src • _points_to_r (blk, (0 : ptrofs)) (DFrac.own (1 : Qp))
          (List.replicate sz (Vundef : val.{g+1})),
        _points_to_r (blk, (0 : ptrofs)) (DFrac.own (1 : Qp))
          (List.replicate sz (Vundef : val.{g+1}))) := by
  let pts : _memRA.{g+1} :=
    _points_to_r (blk, (0 : ptrofs)) (DFrac.own (1 : Qp))
      (List.replicate sz (Vundef : val.{g+1}))
  have hupd : (mem_src, Discrete.CMRA.unit) ~l~>₀ (pts • mem_src, pts • Discrete.CMRA.unit) :=
    Discrete.LocalUpdate.op (z := pts)
      (mem_ra_alloc_valid mem_src mem_tgt blk sz pad SIM BLK WF)
  intro mz hv heq
  obtain ⟨hv', heq'⟩ := hupd mz hv heq
  constructor
  · simpa [pts, Discrete.CMRA.comm] using hv'
  · simpa [pts, Discrete.CMRA.comm, Discrete.CMRA.unit_right_id] using heq'

@[rocq_alias mem_ra_alloc]
theorem mem_ra_alloc (γ : GName) (mem_src : _memRA.{g+1})
    (mem_tgt : Mem.t.{g+1}) (blk : mblock) (sz pad : Nat)
    (SIM : sim_mem mem_src mem_tgt)
    (BLK : blk = mem_tgt.nb + pad)
    (WF : mem_wf mem_tgt) :
    own («Σ» := «Σ») (A := memRA.{g+1}) γ
      (ULift.up
        (Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat)) mem_src) :
          memRA.{g+1}) ⊢
      iprop(|==>
        (own («Σ» := «Σ») (A := memRA.{g+1}) γ
            (ULift.up
              (Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat))
                (mem_src • _points_to_r (blk, (0 : ptrofs)) (DFrac.own (1 : Qp))
                  (List.replicate sz (Vundef : val.{g+1})))) : memRA.{g+1}) ∗
         own («Σ» := «Σ») (A := memRA.{g+1}) γ
            (ULift.up (Discrete.Auth.frag (F := Iris.Discrete.PNat)
              (_points_to_r (blk, (0 : ptrofs)) (DFrac.own (1 : Qp))
                (List.replicate sz (Vundef : val.{g+1})))) : memRA.{g+1}))) := by
  iintro Hauth
  ihave Hupd := own_update γ
    (ulift_update
      (Discrete.Auth.auth_update_alloc (F := Iris.Discrete.PNat)
        (mem_ra_alloc_update mem_src mem_tgt blk sz pad SIM BLK WF)))
  ihave Hupd := Hupd $$ Hauth
  imod Hupd with H
  imodintro
  ieval (rewrite [show
    (ULift.up
        ((Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat))
            (mem_src • _points_to_r (blk, (0 : ptrofs)) (DFrac.own (1 : Qp))
              (List.replicate sz (Vundef : val.{g+1}))) : MemInnerRA.{g+1}) •
          Discrete.Auth.frag (F := Iris.Discrete.PNat)
            (_points_to_r (blk, (0 : ptrofs)) (DFrac.own (1 : Qp))
              (List.replicate sz (Vundef : val.{g+1})))) : memRA.{g+1}) =
      (ULift.up
        (Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat))
          (mem_src • _points_to_r (blk, (0 : ptrofs)) (DFrac.own (1 : Qp))
            (List.replicate sz (Vundef : val.{g+1})))) : memRA.{g+1}) •
        ULift.up (Discrete.Auth.frag (F := Iris.Discrete.PNat)
          (_points_to_r (blk, (0 : ptrofs)) (DFrac.own (1 : Qp))
            (List.replicate sz (Vundef : val.{g+1})))) by rfl,
    own_op]) in H
  iexact H

omit α in
private theorem mem_wf_alloc (mem_tgt : Mem.t.{g+1}) (blk : mblock)
    (sz pad : Nat)
    (BLK : blk = mem_tgt.nb + pad)
    (WF : mem_wf mem_tgt) :
    mem_wf
      { cnts := update mem_tgt.cnts blk
          (fun ofs => if (0 : Int) ≤ ofs ∧ ofs < Int.ofNat sz then some Vundef else none)
        nb := blk + 1 } := by
  intro b ofs v Hload
  by_cases hb : blk = b
  · subst b
    exact Nat.lt_succ_self blk
  · have Hload0 : mem_tgt.cnts b ofs = some v := by
      simpa [update, hb] using Hload
    have hlt := WF b ofs v Hload0
    have hle : mem_tgt.nb ≤ blk := by
      rw [BLK]
      exact Nat.le_add_right _ _
    exact Nat.lt_trans (Nat.lt_of_lt_of_le hlt hle) (Nat.lt_succ_self blk)

omit α in
private theorem sim_mem_alloc (mem_src : _memRA.{g+1})
    (mem_tgt : Mem.t.{g+1}) (blk : mblock) (sz pad : Nat)
    (SIM : sim_mem mem_src mem_tgt)
    (BLK : blk = mem_tgt.nb + pad)
    (WF : mem_wf mem_tgt) :
    sim_mem
      (mem_src • _points_to_r (blk, (0 : ptrofs)) (DFrac.own (1 : Qp))
        (List.replicate sz (Vundef : val.{g+1})))
      { cnts := update mem_tgt.cnts blk
          (fun ofs => if (0 : Int) ≤ ofs ∧ ofs < Int.ofNat sz then some Vundef else none)
        nb := blk + 1 } := by
  intro b ofs
  let pts : _memRA.{g+1} :=
    _points_to_r (blk, (0 : ptrofs)) (DFrac.own (F := Qp) (1 : Qp))
      (List.replicate sz (Vundef : val.{g+1}))
  by_cases hcase : blk = b ∧ (0 : Int) ≤ ofs ∧ ofs < Int.ofNat sz
  · rcases hcase with ⟨hb, hofs_lo, hofs_hi⟩
    subst b
    have hidx : Int.toNat ofs < sz := by
      rw [Iris.Std.Nat2Z.inj_lt]
      simpa [Int.toNat_of_nonneg hofs_lo] using hofs_hi
    have hlookup :
        (List.replicate sz (Vundef : val.{g+1}))[Int.toNat (ofs - 0)]? =
          some (Vundef : val.{g+1}) := by
      simpa [sub_zero] using
        (Iris.Std.List.lookup_replicate_2 (x := (Vundef : val.{g+1})) hidx)
    have HtgtOldNone : mem_tgt.cnts blk ofs = none := by
      cases hcnt : mem_tgt.cnts blk ofs with
      | none => rfl
      | some v =>
          have hb_lt := WF blk ofs v hcnt
          rw [BLK] at hb_lt
          have hle : mem_tgt.nb ≤ mem_tgt.nb + pad := Nat.le_add_right _ _
          exact (Nat.lt_irrefl mem_tgt.nb (Nat.lt_of_le_of_lt hle hb_lt)).elim
    have HsrcOldNone : mem_src blk ofs = none := by
      rcases SIM blk ofs with Hnone | Hsome
      · exact Hnone.1
      · rcases Hsome with ⟨v, _, Htgt⟩
        rw [HtgtOldNone] at Htgt
        cases Htgt
    have Hpts :
        pts blk ofs =
          (some (DFracAgree.mk (F := Qp) (A := valO.{g+1})
              (DFrac.own (F := Qp) (1 : Qp))
              (Vundef : val.{g+1})) :
            Option frac_valO.{g+1}) := by
      simp [pts, _points_to_r, hofs_lo]
      refine ⟨?_, ?_⟩
      · simpa using hofs_hi
      · have hlookup' :
            (List.replicate sz (Vundef : val.{g+1}))[Int.toNat ofs]? =
              some (Vundef : val.{g+1}) := by
          simpa [sub_zero] using hlookup
        simp [hlookup']
    right
    refine ⟨Vundef, ?_, ?_⟩
    · change ((mem_src blk ofs : Option frac_valO.{g+1}) • pts blk ofs) =
        some (DFracAgree.mk (DFrac.own (1 : Qp)) (Vundef : val.{g+1}))
      rw [HsrcOldNone, Hpts]
      rfl
    · simpa [update, hofs_lo, hofs_hi]
  · have HptsNone : pts b ofs = none := by
      simp [pts, _points_to_r]
      intro hb hofs_lo hofs_hi
      exfalso
      exact hcase ⟨hb.symm, hofs_lo, by simpa using hofs_hi⟩
    by_cases hb : blk = b
    · subst b
      have hcond_not : ¬ ((0 : Int) ≤ ofs ∧ ofs < Int.ofNat sz) := by
        intro hofs
        exact hcase ⟨rfl, hofs⟩
      have HtgtOldNone : mem_tgt.cnts blk ofs = none := by
        cases hcnt : mem_tgt.cnts blk ofs with
        | none => rfl
        | some v =>
            have hb_lt := WF blk ofs v hcnt
            rw [BLK] at hb_lt
            have hle : mem_tgt.nb ≤ mem_tgt.nb + pad := Nat.le_add_right _ _
            exact (Nat.lt_irrefl mem_tgt.nb (Nat.lt_of_le_of_lt hle hb_lt)).elim
      have HsrcOldNone : mem_src blk ofs = none := by
        rcases SIM blk ofs with Hnone | Hsome
        · exact Hnone.1
        · rcases Hsome with ⟨v, _, Htgt⟩
          rw [HtgtOldNone] at Htgt
          cases Htgt
      left
      constructor
      · change ((mem_src blk ofs : Option frac_valO.{g+1}) • pts blk ofs) = none
        rw [HsrcOldNone, HptsNone]
        rfl
      · by_cases hofs_lo : (0 : Int) ≤ ofs
        · have hofs_ge : Int.ofNat sz ≤ ofs :=
            le_of_not_gt (fun hofs_hi => hcond_not ⟨hofs_lo, hofs_hi⟩)
          simp [update, hofs_lo]
          simpa using hofs_ge
        · simp [update, hofs_lo]
    · rcases SIM b ofs with Hnone | Hsome
      · left
        constructor
        · change ((mem_src b ofs : Option frac_valO.{g+1}) • pts b ofs) = none
          rw [Hnone.1, HptsNone]
          rfl
        · simpa [update, hb] using Hnone.2
      · rcases Hsome with ⟨v, Hsrc, Htgt⟩
        right
        refine ⟨v, ?_, ?_⟩
        · change ((mem_src b ofs : Option frac_valO.{g+1}) • pts b ofs) =
            some (DFracAgree.mk (DFrac.own (1 : Qp)) v)
          rw [Hsrc, HptsNone]
          rfl
        · simpa [update, hb] using Htgt

@[rocq_alias mem_ra_lookup]
theorem mem_ra_lookup (mem_s : _memRA.{g+1}) (mem_t : Mem.t.{g+1})
    (b : mblock) (ofs : ptrofs) (q : Qp) (v : val.{g+1})
    (SIM : sim_mem mem_s mem_t) :
    iprop(own (memGS.mem_name «Σ»)
        (ULift.up
          (Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat)) mem_s) :
            memRA.{g+1}) ∗
      mem_points_to_singleton («Σ» := «Σ») (b, ofs) (DFrac.own q) v) ⊢
    iprop(⌜mem_s b ofs =
        some (DFracAgree.mk (DFrac.own (1 : Qp)) v) ∧
      mem_t.cnts b ofs = some v⌝) := by
  unfold mem_points_to_singleton mem_points_to_singleton_r
  rw [← own_op]
  refine BIBase.Entails.trans
    (own_valid (γ := memGS.mem_name «Σ»)
      (ULift.up
        ((Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat)) mem_s) •
          Discrete.Auth.frag (F := Iris.Discrete.PNat)
          (discreteFunSingleton b (discreteFunSingleton ofs
            (some (DFracAgree.mk (DFrac.own q) v))))) : memRA.{g+1})) ?_
  apply pure_mono
  intro hvalid
  change ✓ ((Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat)) mem_s) •
    Discrete.Auth.frag (F := Iris.Discrete.PNat)
      (discreteFunSingleton b (discreteFunSingleton ofs
        (some (DFracAgree.mk (DFrac.own q) v))))) at hvalid
  have hvalid' := (Discrete.Auth.both_dfrac_valid_discrete (F := Iris.Discrete.PNat)
    (A := _memRA.{g+1}) (dq := DFrac.own (1 : Iris.Discrete.PNat))
    (a := mem_s)
    (b := discreteFunSingleton b (discreteFunSingleton ofs
      (some (DFracAgree.mk (DFrac.own q) v))))).mp hvalid
  rcases hvalid' with ⟨_, hinc, _⟩
  rcases hinc with ⟨frame, hframe⟩
  have hcell : (some (DFracAgree.mk (DFrac.own q) v) :
      Option frac_valO.{g+1}) ≼ mem_s b ofs := by
    refine ⟨frame b ofs, ?_⟩
    have hb := congrFun hframe b
    have hofs := congrFun hb ofs
    simpa [discreteFunSingleton] using hofs
  rcases SIM b ofs with ⟨hmem, htgt⟩ | ⟨v0, hmem, htgt⟩
  · rw [hmem] at hcell
    rcases hcell with ⟨z, hz⟩
    cases z <;> cases hz
  · have hvv : v = v0 := by
      have hs := (Iris.Discrete.GMap.Some_included.mp (by simpa [hmem] using hcell))
      rcases hs with heq | hincl
      · have hsnd := congrArg Prod.snd heq
        exact Agree.toAgree_inj hsnd
      · exact (DFracAgree.included.mp hincl).2
    subst v0
    exact ⟨hmem, htgt⟩

private theorem option_update_full {A : Type u} [CMRA A]
    (x : Option A) {a a' : A} [Discrete.CMRA.Exclusive a] (ha' : ✓ a') :
    (x, some a) ~l~>₀ (some a', some a') := by
  intro mz hv heq
  constructor
  · exact ha'
  · cases mz with
    | none => rfl
    | some mz' =>
        cases mz' with
        | none => rfl
        | some z =>
            exfalso
            change x = some (a • z) at heq
            rw [heq] at hv
            change ✓ (a • z) at hv
            exact Discrete.CMRA.exclusive_l (x := a) z hv

private theorem option_delete_full {A : Type u} [CMRA A]
    (x : Option A) {a : A} [Discrete.CMRA.Exclusive a] :
    (x, some a) ~l~>₀ (none, none) := by
  intro mz hv heq
  constructor
  · trivial
  · cases mz with
    | none => rfl
    | some mz' =>
        cases mz' with
        | none => rfl
        | some z =>
            exfalso
            change x = some (a • z) at heq
            rw [heq] at hv
            change ✓ (a • z) at hv
            exact Discrete.CMRA.exclusive_l (x := a) z hv

private theorem discreteFunLocalUpdate {K : Type u} {B : K → Type v}
    [∀ k, UCMRA (B k)] (f g f' g' : DiscreteFun B)
    (h : ∀ k, (f k, g k) ~l~>₀ (f' k, g' k)) :
    (f, g) ~l~>₀ (f', g') := by
  intro mz hv heq
  constructor
  · intro k
    cases mz with
    | none =>
        exact (h k none (hv k) (congrFun heq k)).1
    | some mf =>
        exact (h k (some (mf k)) (hv k) (congrFun heq k)).1
  · funext k
    cases mz with
    | none =>
        exact (h k none (hv k) (congrFun heq k)).2
    | some mf =>
        exact (h k (some (mf k)) (hv k) (congrFun heq k)).2

private theorem mem_ra_update_update (v_new v : val.{g+1}) (mem_s : _memRA.{g+1})
    (b : mblock) (ofs : ptrofs) :
    (ULift.up
      ((Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat)) mem_s :
          MemInnerRA.{g+1}) •
        Discrete.Auth.frag (F := Iris.Discrete.PNat)
        (discreteFunSingleton b (discreteFunSingleton ofs
          (some (DFracAgree.mk (DFrac.own (1 : Qp)) v))))) : memRA.{g+1}) ~~>₀
      (ULift.up
        ((Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat))
          (mem_ra_upd mem_s b ofs
            (some (DFracAgree.mk (DFrac.own (1 : Qp)) v_new))) :
            MemInnerRA.{g+1}) •
        Discrete.Auth.frag (F := Iris.Discrete.PNat)
          (discreteFunSingleton b (discreteFunSingleton ofs
            (some (DFracAgree.mk (DFrac.own (1 : Qp)) v_new))))) : memRA.{g+1}) := by
  apply ulift_update
  apply Discrete.Auth.auth_update
  apply discreteFunLocalUpdate
  intro b2
  apply discreteFunLocalUpdate
  intro o2
  by_cases hb : b = b2
  · subst b2
    by_cases ho : ofs = o2
    · subst o2
      simp [mem_ra_upd, discreteFunSingleton]
      apply option_update_full
      exact ⟨Discrete.DFrac.valid_own_one, Iris.Agree.toAgree_valid⟩
    · simp [mem_ra_upd, discreteFunSingleton, ho]
      exact Discrete.LocalUpdate.id _
  · have hblk' : b2 ≠ b := by
      intro h
      exact hb h.symm
    simp [mem_ra_upd, discreteFunSingleton, hb, hblk']
    exact Discrete.LocalUpdate.id _

private theorem mem_ra_free_update (v : val.{g+1}) (mem_s : _memRA.{g+1})
    (b : mblock) (ofs : ptrofs) :
    (ULift.up
      ((Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat)) mem_s :
          MemInnerRA.{g+1}) •
        Discrete.Auth.frag (F := Iris.Discrete.PNat)
        (discreteFunSingleton b (discreteFunSingleton ofs
          (some (DFracAgree.mk (DFrac.own (1 : Qp)) v))))) : memRA.{g+1}) ~~>₀
      (ULift.up
        (Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat))
          (mem_ra_upd mem_s b ofs none)) : memRA.{g+1}) := by
  apply ulift_update
  apply Discrete.Auth.auth_update_dealloc
  apply discreteFunLocalUpdate
  intro b2
  apply discreteFunLocalUpdate
  intro o2
  by_cases hb : b = b2
  · subst b2
    by_cases ho : ofs = o2
    · subst o2
      simp [mem_ra_upd, discreteFunSingleton]
      apply option_delete_full
    · simp [mem_ra_upd, discreteFunSingleton, ho]
      exact Discrete.LocalUpdate.id _
  · have hblk' : b2 ≠ b := by
      intro h
      exact hb h.symm
    simp [mem_ra_upd, discreteFunSingleton, hb, hblk']
    exact Discrete.LocalUpdate.id _

@[rocq_alias mem_ra_update]
theorem mem_ra_update (v_new v : val.{g+1}) (mem_s : _memRA.{g+1})
    (mem_t : Mem.t.{g+1}) (b : mblock) (ofs : ptrofs) :
    sim_mem mem_s mem_t →
    iprop(own (memGS.mem_name «Σ»)
        (ULift.up
          (Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat)) mem_s) :
            memRA.{g+1}) ∗
      mem_points_to_singleton («Σ» := «Σ») (b, ofs)
        (DFrac.own (1 : Qp)) v) ⊢
    iprop(|==>
      (own (memGS.mem_name «Σ»)
          (ULift.up (Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat))
            (mem_ra_upd mem_s b ofs
              (some (DFracAgree.mk (DFrac.own (1 : Qp)) v_new)))) :
                memRA.{g+1}) ∗
       mem_points_to_singleton («Σ» := «Σ») (b, ofs)
          (DFrac.own (1 : Qp)) v_new)) := by
  intro _
  unfold mem_points_to_singleton mem_points_to_singleton_r
  iintro H
  icases H with ⟨AuthOwn, FragOwn⟩
  ihave Hupd := own_update_2 (memGS.mem_name «Σ»)
    (UPD := mem_ra_update_update v_new v mem_s b ofs)
  ihave Hupd := Hupd $$ [AuthOwn FragOwn]
  · isplitl [AuthOwn]
    · isimp only [Discrete.Auth.auth, Discrete.View.Auth] at AuthOwn
      iexact AuthOwn
    · isimp only [Discrete.Auth.frag, Discrete.View.Frag] at FragOwn
      iexact FragOwn
  · imod Hupd with H
    imodintro
    ieval (rewrite [show
      (ULift.up
          ((Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat))
              (mem_ra_upd mem_s b ofs
                (some (DFracAgree.mk (DFrac.own (1 : Qp)) v_new))) :
                MemInnerRA.{g+1}) •
            Discrete.Auth.frag (F := Iris.Discrete.PNat)
              (discreteFunSingleton b (discreteFunSingleton ofs
                (some (DFracAgree.mk (DFrac.own (1 : Qp)) v_new))))) :
            memRA.{g+1}) =
        (ULift.up
          (Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat))
            (mem_ra_upd mem_s b ofs
              (some (DFracAgree.mk (DFrac.own (1 : Qp)) v_new)))) :
              memRA.{g+1}) •
          ULift.up (Discrete.Auth.frag (F := Iris.Discrete.PNat)
            (discreteFunSingleton b (discreteFunSingleton ofs
              (some (DFracAgree.mk (DFrac.own (1 : Qp)) v_new))))) by rfl,
      own_op]) in H
    iexact H

@[rocq_alias mem_ra_free]
theorem mem_ra_free (mem_s : _memRA.{g+1}) (mem_t : Mem.t.{g+1})
    (b : mblock) (ofs : ptrofs) (v : val.{g+1}) :
    sim_mem mem_s mem_t →
    mem_wf mem_t →
    iprop(own (memGS.mem_name «Σ»)
        (ULift.up
          (Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat)) mem_s) :
            memRA.{g+1}) ∗
      mem_points_to_singleton («Σ» := «Σ») (b, ofs)
        (DFrac.own (1 : Qp)) v) ⊢
    iprop(|==>
      own (memGS.mem_name «Σ»)
        (ULift.up (Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat))
          (mem_ra_upd mem_s b ofs none)) : memRA.{g+1})) := by
  intro _ _
  unfold mem_points_to_singleton mem_points_to_singleton_r
  rw [← own_op]
  exact own_update (memGS.mem_name «Σ»)
    (mem_ra_free_update v mem_s b ofs)

@[rocq_alias mem_ra_cmp]
theorem mem_ra_cmp (mem_s : _memRA.{g+1}) (mem_t : Mem.t.{g+1})
    (p0 : val.{g+1}) (q0 : Qp) (v0 : val.{g+1})
    (p1 : val.{g+1}) (q1 : Qp) (v1 : val.{g+1})
    (succ : Int)
    (SIM : sim_mem mem_s mem_t)
    (CMP : MemA.compare_val p0 p1 = Vint succ) :
    iprop(own (memGS.mem_name «Σ»)
        (ULift.up
          (Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat)) mem_s) :
            memRA.{g+1}) ∗
      MemA.val_r («Σ» := «Σ») p0 q0 v0 ∗
      MemA.val_r («Σ» := «Σ») p1 q1 v1) ⊢
    iprop(⌜Mem.vcmp mem_t p0 p1 = some (decide (succ = 1))⌝) := by
  iintro H
  icases H with ⟨B, P1, P2⟩
  cases p0 with
  | Vint n0 =>
      cases p1 with
      | Vint n1 =>
          simp [MemA.val_r, MemA.compare_val, Mem.vcmp] at CMP ⊢
          ipure_intro
          by_cases h : n0 = n1
          · subst n1
            simp at CMP
            omega
          · simp [h] at CMP ⊢
            omega
      | Vptr blkofs1 =>
          by_cases h0 : n0 = 0
          · subst n0
            ihave Hlu := (mem_ra_lookup mem_s mem_t blkofs1.1 blkofs1.2 q1 v1 SIM)
            ihave Hlu := Hlu $$ [B P2]
            · isplitl [B]
              · iexact B
              · iunfold MemA.val_r in P2
                iexact P2
            · icases Hlu with %hlu
              ipure_intro
              rcases hlu with ⟨_, hcnt⟩
              have hsucc : succ = 0 := by
                simpa [MemA.compare_val] using CMP.symm
              simp [Mem.vcmp, Mem.valid_ptr, hcnt, hsucc]
          · simp [MemA.compare_val, h0] at CMP
      | Vundef =>
          simp [MemA.compare_val] at CMP
  | Vptr blkofs0 =>
      cases p1 with
      | Vint n1 =>
          by_cases h1 : n1 = 0
          · subst n1
            ihave Hlu := (mem_ra_lookup mem_s mem_t blkofs0.1 blkofs0.2 q0 v0 SIM)
            ihave Hlu := Hlu $$ [B P1]
            · isplitl [B]
              · iexact B
              · iunfold MemA.val_r in P1
                iexact P1
            · icases Hlu with %hlu
              ipure_intro
              rcases hlu with ⟨_, hcnt⟩
              have hsucc : succ = 0 := by
                simpa [MemA.compare_val] using CMP.symm
              simp [Mem.vcmp, Mem.valid_ptr, hcnt, hsucc]
          · simp [MemA.compare_val, h1] at CMP
      | Vptr blkofs1 =>
          ihave Hlu := (mem_ra_lookup_two mem_s mem_t
            blkofs0.1 blkofs0.2 q0 v0 blkofs1.1 blkofs1.2 q1 v1 SIM)
          ihave Hlu := Hlu $$ [B P1 P2]
          · isplitl [B]
            · iexact B
            · isplitl [P1]
              · iunfold MemA.val_r in P1
                iexact P1
              · iunfold MemA.val_r in P2
                iexact P2
          · icases Hlu with %hlu
            ipure_intro
            rcases hlu with ⟨hcnt0, hcnt1⟩
            simp [MemA.compare_val, Mem.vcmp, Mem.valid_ptr, hcnt0, hcnt1] at CMP ⊢
            by_cases h : blkofs0.1 = blkofs1.1 ∧ blkofs0.2 = blkofs1.2
            · have hsucc : succ = 1 := by
                have hc : (1 : Int) = succ := by
                  simpa [h] using CMP
                exact hc.symm
              simp [h, hsucc]
            · have hsucc : succ = 0 := by
                have hc : (0 : Int) = succ := by
                  simpa [h] using CMP
                exact hc.symm
              simp [hsucc]
              intro hb ho
              exact h ⟨hb, ho⟩
      | Vundef =>
          simp [MemA.compare_val] at CMP
  | Vundef =>
      cases p1 <;> simp [MemA.compare_val] at CMP

end RA

namespace MemIA

universe g

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} [α : GAT.t.{g+2}]
variable [β : GATIntp.t (iProp «Σ») α] {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [memGS «Σ»]

variable (genv : GEnv.t.{g+1}) (sp : specmap.{g+1} «Σ»)

@[rocq_alias MemIA.Ist]
def Ist (STATE : stateGS «Σ») : iProp «Σ» :=
  iprop(∃ mem_tgt : Mem.t.{g+1}, ∃ mem_src : _memRA.{g+1},
    (MemI.v_mem ↦tgt (((mem_tgt : Mem.t.{g+1})↑) : Any.t.{g+1})) ∗
    ⌜sim_mem mem_src mem_tgt ∧ mem_wf mem_tgt⌝ ∗
    |==> own (memGS.mem_name «Σ»)
      (ULift.up
        (Discrete.Auth.auth (F := Iris.Discrete.PNat) (DFrac.own (1 : Iris.Discrete.PNat)) mem_src) :
          memRA.{g+1}))

@[rocq_alias MemIA.MemA]
abbrev SRC (sp : specmap.{g+1} «Σ») : Mod.t.{g+1} «Σ» :=
  CRIS.MemA.t (Γ := Γ) (α := α) (β := β) (τ := τ) sp

@[rocq_alias MemIA.MemI]
abbrev TGT (genv : GEnv.t.{g+1}) : Mod.t.{g+1} «Σ» :=
  CRIS.MemI.t (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) genv

@[rocq_alias MemIA.IstFull]
abbrev IstFull : stateGS «Σ» → iProp «Σ» :=
  Ist («Σ» := «Σ»)

private theorem smod_sandbox_lookup_of_fnsems
    (sp : specmap.{g+1} «Σ») (sm : SMod.t.{g+1} «Σ») {fno : fname}
    {x : fnsem_type.{g+1} «Σ»}
    (h : PartialMap.get? (SMod.fnsems sm) fno = some (some x)) :
    PartialMap.get? (sandbox_fnsemmap (Mod.fnsems
      (SMod.to_mod (Γ := Γ) (α := α) (β := β) sp sm))) fno =
        some (SB.sandbox_body (SMod.fnsem_to_mod
          (Γ := Γ) (α := α) (β := β) sp x)) := by
  rw [sandbox_fnsemmap_lookup]
  unfold SMod.to_mod Mod.fnsems
  rw [cStart_lookup_extTreeMap_map, h]
  rfl

@[rocq_alias MemIA.mem_get]
def mem_get (mem : _memRA.{g+1}) (b : mblock) (ofs : ptrofs) : val.{g+1} := by
  classical
  exact match mem b ofs with
    | some (_, a) => if h : ✓ a then (Iris.Agree.toAgree_uninj h).choose else Vundef
    | none => Vundef

omit α in
private theorem memHdr_exports_load :
    fn_name MemHdr.load.{g+1} ∈ MemHdr.exports := by
  unfold MemHdr.exports
  rw [← Iris.Std.LawfulSet.mem_ofList (S := GSet String)]
  simp [MemHdr.alloc, MemHdr.free, MemHdr.load, MemHdr.store, MemHdr.cmp,
    MemHdr.cas, fnsig, fn_name]

omit α in
private theorem memHdr_exports_store :
    fn_name MemHdr.store.{g+1} ∈ MemHdr.exports := by
  unfold MemHdr.exports
  rw [← Iris.Std.LawfulSet.mem_ofList (S := GSet String)]
  simp [MemHdr.alloc, MemHdr.free, MemHdr.load, MemHdr.store, MemHdr.cmp,
    MemHdr.cas, fnsig, fn_name]

omit α in
private theorem memHdr_exports_cmp :
    fn_name MemHdr.cmp.{g+1} ∈ MemHdr.exports := by
  unfold MemHdr.exports
  rw [← Iris.Std.LawfulSet.mem_ofList (S := GSet String)]
  simp [MemHdr.alloc, MemHdr.free, MemHdr.load, MemHdr.store, MemHdr.cmp,
    MemHdr.cas, fnsig, fn_name]

omit β [memGS «Σ»] in
private theorem memI_fnsems_lookup_load :
    PartialMap.get? (MemI.fnsems («Σ» := «Σ»))
      (fname.funid (fn_name MemHdr.load.{g+1})) =
        some (some (MemI.mask («Σ» := «Σ»),
          (none, cfunU (E := crisE.{g+1} «Σ») MemHdr.load.{g+1}
            MemI.load))) := by
  unfold MemI.fnsems
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]

omit β [memGS «Σ»] in
private theorem memI_fnsems_lookup_store :
    PartialMap.get? (MemI.fnsems («Σ» := «Σ»))
      (fname.funid (fn_name MemHdr.store.{g+1})) =
        some (some (MemI.mask («Σ» := «Σ»),
          (none, cfunU (E := crisE.{g+1} «Σ») MemHdr.store.{g+1}
            MemI.store))) := by
  unfold MemI.fnsems
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]

omit β [memGS «Σ»] in
private theorem memI_fnsems_lookup_cmp :
    PartialMap.get? (MemI.fnsems («Σ» := «Σ»))
      (fname.funid (fn_name MemHdr.cmp.{g+1})) =
        some (some (MemI.mask («Σ» := «Σ»),
          (none, cfunU (E := crisE.{g+1} «Σ») MemHdr.cmp.{g+1}
            MemI.cmp))) := by
  unfold MemI.fnsems
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]

omit β [memGS «Σ»] in
private theorem memI_fnsems_lookup_cas :
    PartialMap.get? (MemI.fnsems («Σ» := «Σ»))
      (fname.funid (fn_name MemHdr.cas.{g+1})) =
        some (some (MemI.mask («Σ» := «Σ»),
          (none, cfunU (E := crisE.{g+1} «Σ») MemHdr.cas.{g+1}
            MemI.cas))) := by
  unfold MemI.fnsems
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert_ne (by decide)]
  rw [Iris.Std.LawfulPartialMap.ofList_cons, Iris.Std.lookup_insert]

omit α in
private theorem compare_val_succ_bool (v0 v1 : val.{g+1}) (succ : Int)
    (CMP : MemA.compare_val v0 v1 = Vint succ) :
    (Vint (if decide (succ = 1) then 1 else 0) : val.{g+1}) = Vint succ := by
  cases v0 with
  | Vint n0 =>
      cases v1 with
      | Vint n1 =>
          simp [MemA.compare_val] at CMP ⊢
          by_cases h : n0 = n1
          · simp [h] at CMP ⊢
            omega
          · simp [h] at CMP ⊢
            omega
      | Vptr blkofs1 =>
          by_cases h0 : n0 = 0
          · subst n0
            simp [MemA.compare_val] at CMP ⊢
            omega
          · simp [MemA.compare_val, h0] at CMP
      | Vundef =>
          simp [MemA.compare_val] at CMP
  | Vptr blkofs0 =>
      cases v1 with
      | Vint n1 =>
          by_cases h1 : n1 = 0
          · subst n1
            simp [MemA.compare_val] at CMP ⊢
            omega
          · simp [MemA.compare_val, h1] at CMP
      | Vptr blkofs1 =>
          simp [MemA.compare_val] at CMP ⊢
          by_cases h : blkofs0.1 = blkofs1.1 ∧ blkofs0.2 = blkofs1.2
          · simp [h] at CMP ⊢
            omega
          · simp [h] at CMP ⊢
            omega
      | Vundef =>
          simp [MemA.compare_val] at CMP
  | Vundef =>
      cases v1 <;> simp [MemA.compare_val] at CMP

@[rocq_alias MemIA.simF_alloc]
theorem simF_alloc [STATE : stateGS «Σ»] :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (ctx := contextuality.open)
      (Ks := SRC (Γ := Γ) (α := α) (β := β) (τ := τ) sp)
      (Kt := TGT (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) genv)
      (Ist := IstFull («Σ» := «Σ») STATE)
      (fname.funid (fn_name MemHdr.alloc.{g+1})) := by
  iunfold ISim.sim_fun
  iintro %WFS %WFT %fl_src %EXTS %fl_tgt %EXTT %fs %Hfs
  unfold SRC CRIS.MemA.t at EXTS
  rw [ISim.fnsem_ext_weaken EXTS (smod_sandbox_lookup_of_fnsems
    (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) sp
    (MemA.smod («Σ» := «Σ»)) (h := by rfl))] at Hfs
  cases Hfs
  iexists (SB.sandbox_body
    (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ») (MemI.mask («Σ» := «Σ»),
        (none, cfunU (E := crisE.{g+1} «Σ») MemHdr.alloc.{g+1} MemI.alloc))))
  isplitl []
  · ipure_intro
    apply ISim.fnsem_ext_weaken EXTT
    exact smod_sandbox_lookup_of_fnsems
      (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ») (MemI.smod («Σ» := «Σ») genv) (h := by rfl)
  _cStart_fun_body
  rename_i _ _ _ _ arg
  irename: (IstFull («Σ» := «Σ») STATE) => IST
  unfold MemI.alloc
  letI cMaskPassTake :
      (X : Type (g+2)) →
        CMaskPass (MemA.mask («Σ» := «Σ»))
          (subevent (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X
            (coreE.Take X)) := fun X =>
    { eq := by
        simp [MemA.mask, msk_scp, CFilter.msk_filter_in, msk_true,
          SB.msk_default, subevent_core_cris_eq] }
  letI cMaskPassAssume :
      (P : iProp «Σ») →
        CMaskPass (MemA.mask («Σ» := «Σ»))
          (subevent (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ»)
            EventUnit.{g+1} (agE.Assume P)) := fun P =>
    { eq := by
        simp [MemA.mask, msk_scp, CFilter.msk_filter_in, msk_true,
          SB.msk_default, subevent_ag_cris_eq] }
  wstep_s
  iintro %szMeta
  let sz : Nat := szMeta.down
  wstep_s
  iintro %varg
  wstep_s
  iintro ASM
  iunfold MemA.alloc, fspec_simple, fspec_mk in ASM
  icases ASM with ⟨Hvarg, HPRE⟩
  ipure Hvarg
  rw [Hvarg]
  ipure HPRE
  rcases HPRE with ⟨Harg, Hbound⟩
  rw [Harg]
  iunfold IstFull, Ist in IST
  icases IST as (mem_tgt mem_src) ⟨MEM, HINV, HBupd⟩
  ipure HINV
  rcases HINV with ⟨Hsim, Hwf⟩
  imod HBupd as B
  letI cMaskPassSGetMem :
      CMaskPass (MemI.mask («Σ» := «Σ»))
        (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
          Any.t.{g+1} (pgE.SGet MemI.v_mem)) :=
    { eq := by
        simp [MemI.mask, MemI.scopes, MemI.v_mem, msk_real, msk_scp,
          SB.msk_default, subevent_pg_cris_eq]
        exact bool_decide_eq_true_2 True True.intro }
  letI hArgs : COptionNorm (pargs [Tint] [Vint (Int.ofNat sz)])
      (some (ULift.up (Int.ofNat sz))) := ⟨rfl⟩
  cStepsT
  rw [hArgs.eq]
  cStepsT
  iexists (((mem_tgt : Mem.t.{g+1})↑) : Any.t.{g+1})
  isplitl [MEM]
  · iexact MEM
  iintro MEM
  cStepsT
  have Hcond :
      (0 : Int) ≤ 8 * Int.ofNat sz ∧
        8 * Int.ofNat sz < modulus_64 := by
    constructor
    · simpa using Int.mul_nonneg (by decide : (0 : Int) ≤ 8) (Int.natCast_nonneg sz)
    · simpa [sz] using Hbound
  rw [ite_eq_left Hcond]
  cStepsT
  iintro %pad
  let padNat : Nat := pad.down
  let blk : mblock := mem_tgt.nb + padNat
  let mem_tgt1 : Mem.t.{g+1} :=
    { cnts := update mem_tgt.cnts blk
        (fun ofs => if (0 : Int) ≤ ofs ∧ ofs < Int.ofNat sz then some Vundef else none)
      nb := blk + 1 }
  letI cMaskPassSPutMem :
      (v : Any.t.{g+1}) →
        CMaskPass (MemI.mask («Σ» := «Σ»))
          (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
            EventUnit.{g+1} (pgE.SPut MemI.v_mem v)) := fun v =>
    { eq := by
        simp [MemI.mask, MemI.scopes, MemI.v_mem, msk_real, msk_scp,
          SB.msk_default, subevent_pg_cris_eq]
        exact bool_decide_eq_true_2 True True.intro }
  cStepsT
  iexists (((mem_tgt : Mem.t.{g+1})↑) : Any.t.{g+1})
  isplitl [MEM]
  · iexact MEM
  iintro MEM
  cStepsT
  ihave Halloc := mem_ra_alloc (α := α) (β := β)
    (memGS.mem_name «Σ») mem_src mem_tgt blk sz padNat Hsim (by rfl) Hwf
  ihave Halloc := Halloc $$ B
  imod Halloc as Halloc
  icases Halloc with ⟨B, WHT⟩
  ihave WHT := points_to_transform (α := α) (β := β)
    blk (0 : ptrofs) (1 : Qp) (List.replicate sz (Vundef : val.{g+1})) $$ WHT
  cStepsS
  cForceS (((Vptr (blk, 0) : val.{g+1})↑) : Any.t.{g+1})
  cNormS
  cForceS (((Vptr (blk, 0) : val.{g+1})↑) : Any.t.{g+1})
  cNormS
  iapply wsim_guarantee_src
  isplitl [WHT]
  · iunfold MemA.alloc, fspec_simple, fspec_mk
    isplitl []
    · ipure_intro
      rfl
    · iexists blk
      isplitl []
      · ipure_intro
        rfl
      · iunfold mem_points_to
        dsimp only [sz]
        iexact WHT
  · cNormS
    have HsimAlloc :
        sim_mem
          (mem_src • _points_to_r (blk, (0 : ptrofs)) (DFrac.own (1 : Qp))
            (List.replicate sz (Vundef : val.{g+1})))
          mem_tgt1 := by
      exact sim_mem_alloc mem_src mem_tgt blk sz padNat Hsim (by rfl) Hwf
    have HwfAlloc : mem_wf mem_tgt1 := by
      exact mem_wf_alloc mem_tgt blk sz padNat (by rfl) Hwf
    iapply wsim_ret
    iunfold ist_with_eq
    isplitl []
    · ipure_intro
      rfl
    · iunfold IstFull, Ist
      iexists mem_tgt1
      iexists (mem_src • _points_to_r (blk, (0 : ptrofs))
        (DFrac.own (1 : Qp)) (List.replicate sz (Vundef : val.{g+1})))
      isplitl [MEM]
      · isimp only [Mem.alloc, Mem.mem_pad] at MEM
        dsimp only [mem_tgt1, blk, padNat, sz]
        iexact MEM
      isplitl []
      · ipure_intro
        exact ⟨HsimAlloc, HwfAlloc⟩
      · imodintro
        iexact B

@[rocq_alias MemIA.simF_free]
theorem simF_free [STATE : stateGS «Σ»] :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (ctx := contextuality.open)
      (Ks := SRC (Γ := Γ) (α := α) (β := β) (τ := τ) sp)
      (Kt := TGT (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) genv)
      (Ist := IstFull («Σ» := «Σ») STATE)
      (fname.funid (fn_name MemHdr.free.{g+1})) := by
  iunfold ISim.sim_fun
  iintro %WFS %WFT %fl_src %EXTS %fl_tgt %EXTT %fs %Hfs
  unfold SRC CRIS.MemA.t at EXTS
  rw [ISim.fnsem_ext_weaken EXTS (smod_sandbox_lookup_of_fnsems
    (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) sp
    (MemA.smod («Σ» := «Σ»)) (h := by rfl))] at Hfs
  cases Hfs
  iexists (SB.sandbox_body
    (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ») (MemI.mask («Σ» := «Σ»),
        (none, cfunU (E := crisE.{g+1} «Σ») MemHdr.free.{g+1} MemI.free))))
  isplitl []
  · ipure_intro
    apply ISim.fnsem_ext_weaken EXTT
    exact smod_sandbox_lookup_of_fnsems
      (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ») (MemI.smod («Σ» := «Σ») genv) (h := by rfl)
  _cStart_fun_body
  rename_i _ _ _ _ arg
  irename: (IstFull («Σ» := «Σ») STATE) => IST
  unfold MemI.free
  letI cMaskPassTake :
      (X : Type (g+2)) →
        CMaskPass (MemA.mask («Σ» := «Σ»))
          (subevent (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X
            (coreE.Take X)) := fun X =>
    { eq := by
        simp [MemA.mask, msk_scp, CFilter.msk_filter_in, msk_true,
          SB.msk_default, subevent_core_cris_eq] }
  letI cMaskPassAssume :
      (P : iProp «Σ») →
        CMaskPass (MemA.mask («Σ» := «Σ»))
          (subevent (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ»)
            EventUnit.{g+1} (agE.Assume P)) := fun P =>
    { eq := by
        simp [MemA.mask, msk_scp, CFilter.msk_filter_in, msk_true,
          SB.msk_default, subevent_ag_cris_eq] }
  wstep_s
  iintro %m
  rcases m with ⟨blk, rest⟩
  rcases rest with ⟨ofs, v⟩
  wstep_s
  iintro %varg
  wstep_s
  iintro ASM
  iunfold MemA.free, fspec_simple, fspec_mk in ASM
  icases ASM with ⟨Hvarg, Hpt⟩
  ipure Hvarg
  rw [Hvarg]
  icases Hpt with ⟨Harg, Hpt⟩
  ipure Harg
  rw [Harg]
  iunfold IstFull, Ist in IST
  icases IST as (mem_tgt mem_src) ⟨MEM, HINV, HBupd⟩
  ipure HINV
  rcases HINV with ⟨Hsim, Hwf⟩
  imod HBupd as B
  letI cMaskPassSGetMem :
      CMaskPass (MemI.mask («Σ» := «Σ»))
        (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
          Any.t.{g+1} (pgE.SGet MemI.v_mem)) :=
    { eq := by
        simp [MemI.mask, MemI.scopes, MemI.v_mem, msk_real, msk_scp,
          SB.msk_default, subevent_pg_cris_eq]
        exact bool_decide_eq_true_2 True True.intro }
  letI cMaskPassSPutMem :
      (v' : Any.t.{g+1}) →
        CMaskPass (MemI.mask («Σ» := «Σ»))
          (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
            EventUnit.{g+1} (pgE.SPut MemI.v_mem v')) := fun v' =>
    { eq := by
        simp [MemI.mask, MemI.scopes, MemI.v_mem, msk_real, msk_scp,
          SB.msk_default, subevent_pg_cris_eq]
        exact bool_decide_eq_true_2 True True.intro }
  letI hArgs : COptionNorm (pargs [Tptr] [Vptr (blk, ofs)])
      (some (ULift.up (blk, ofs))) := ⟨rfl⟩
  cStepsS
  cStepsT
  rw [hArgs.eq]
  cStepsT
  iexists (((mem_tgt : Mem.t.{g+1})↑) : Any.t.{g+1})
  isplitl [MEM]
  · iexact MEM
  iintro MEM
  cStepsT
  icases +keep (mem_ra_lookup (α := α) (β := β)
      (mem_s := mem_src) (mem_t := mem_tgt) (b := blk) (ofs := ofs)
      (q := (1 : Qp)) (v := v) (SIM := Hsim)) $$ [B Hpt] with %Hlu
  · isplitl [B]
    · iexact B
    · iexact Hpt
  rcases Hlu with ⟨HsrcCell, Hcnt⟩
  let mem_tgt1 : Mem.t.{g+1} :=
    { cnts := update mem_tgt.cnts blk (update (mem_tgt.cnts blk) ofs none)
      nb := mem_tgt.nb }
  letI hFree : COptionNorm (Mem.free mem_tgt (blk, ofs)) (some mem_tgt1) :=
    ⟨by simp [Mem.free, mem_tgt1, Hcnt]⟩
  cStepsT
  rw [hFree.eq]
  cStepsT
  iexists (((mem_tgt : Mem.t.{g+1})↑) : Any.t.{g+1})
  isplitl [MEM]
  · iexact MEM
  iintro MEM
  cStepsT
  ihave Hfree := mem_ra_free (α := α) (β := β) mem_src mem_tgt blk ofs v Hsim Hwf
  ihave Hfree := Hfree $$ [B Hpt]
  · isplitl [B]
    · iexact B
    · iexact Hpt
  · imod Hfree as B
    cStepsS
    cForceS (((Vint (Int.ofNat 0) : val.{g+1})↑) : Any.t.{g+1})
    cNormS
    cForceS (((Vint (Int.ofNat 0) : val.{g+1})↑) : Any.t.{g+1})
    cNormS
    iapply wsim_guarantee_src
    isplitl []
    · iunfold MemA.free, fspec_simple, fspec_mk
      ipure_intro
      constructor <;> rfl
    · cNormS
      cNormT
      have HsimFree : sim_mem (mem_ra_upd mem_src blk ofs none) mem_tgt1 := by
        intro b0 ofs0
        by_cases hb : blk = b0
        · subst b0
          by_cases ho : ofs = ofs0
          · subst ofs0
            left
            constructor
            · simp [mem_ra_upd]
            · simp [mem_tgt1, update]
          · have Hold := Hsim blk ofs0
            have HsrcNe : mem_ra_upd mem_src blk ofs none blk ofs0 = mem_src blk ofs0 := by
              simp [mem_ra_upd, ho]
            have HtgtNe : mem_tgt1.cnts blk ofs0 = mem_tgt.cnts blk ofs0 := by
              simp [mem_tgt1, update, ho]
            rcases Hold with Hnone | Hsome
            · left
              constructor
              · rw [HsrcNe]
                exact Hnone.1
              · rw [HtgtNe]
                exact Hnone.2
            · rcases Hsome with ⟨v0, Hsrc0, Htgt0⟩
              right
              exact ⟨v0, by rw [HsrcNe]; exact Hsrc0, by rw [HtgtNe]; exact Htgt0⟩
        · have Hold := Hsim b0 ofs0
          have HsrcNe : mem_ra_upd mem_src blk ofs none b0 ofs0 = mem_src b0 ofs0 := by
            simp [mem_ra_upd, hb]
          have HtgtNe : mem_tgt1.cnts b0 ofs0 = mem_tgt.cnts b0 ofs0 := by
            simp [mem_tgt1, update, hb]
          rcases Hold with Hnone | Hsome
          · left
            constructor
            · rw [HsrcNe]
              exact Hnone.1
            · rw [HtgtNe]
              exact Hnone.2
          · rcases Hsome with ⟨v0, Hsrc0, Htgt0⟩
            right
            exact ⟨v0, by rw [HsrcNe]; exact Hsrc0, by rw [HtgtNe]; exact Htgt0⟩
      have HwfFree : mem_wf mem_tgt1 := by
        intro b0 ofs0 v0 Hload
        by_cases hb : blk = b0
        · subst b0
          by_cases ho : ofs = ofs0
          · subst ofs0
            simp [mem_tgt1, update] at Hload
          · have Hload0 : mem_tgt.cnts blk ofs0 = some v0 := by
              simpa [mem_tgt1, update, ho] using Hload
            exact Hwf blk ofs0 v0 Hload0
        · have Hload0 : mem_tgt.cnts b0 ofs0 = some v0 := by
            simpa [mem_tgt1, update, hb] using Hload
          exact Hwf b0 ofs0 v0 Hload0
      iapply wsim_ret
      iunfold ist_with_eq
      isplitl []
      · ipure_intro
        rfl
      · iunfold IstFull, Ist
        iexists mem_tgt1
        iexists (mem_ra_upd mem_src blk ofs none)
        isplitl [MEM]
        · iexact MEM
        isplitl []
        · ipure_intro
          exact ⟨HsimFree, HwfFree⟩
        · imodintro
          iexact B

@[rocq_alias MemIA.simF_load]
theorem simF_load [STATE : stateGS «Σ»] :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (ctx := contextuality.open)
      (Ks := SRC (Γ := Γ) (α := α) (β := β) (τ := τ) sp)
      (Kt := TGT (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) genv)
      (Ist := IstFull («Σ» := «Σ») STATE)
      (fname.funid (fn_name MemHdr.load.{g+1})) := by
  iunfold ISim.sim_fun
  iintro %WFS %WFT %fl_src %EXTS %fl_tgt %EXTT %fs %Hfs
  unfold SRC CRIS.MemA.t at EXTS
  rw [ISim.fnsem_ext_weaken EXTS (smod_sandbox_lookup_of_fnsems
    (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) sp
    (MemA.smod («Σ» := «Σ»)) (h := by rfl))] at Hfs
  cases Hfs
  iexists (SB.sandbox_body
    (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ») (MemI.mask («Σ» := «Σ»),
        (none, cfunU (E := crisE.{g+1} «Σ») MemHdr.load.{g+1} MemI.load))))
  isplitl []
  · ipure_intro
    apply ISim.fnsem_ext_weaken EXTT
    exact smod_sandbox_lookup_of_fnsems
      (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ») (MemI.smod («Σ» := «Σ») genv)
      (h := memI_fnsems_lookup_load («Σ» := «Σ») (α := α))
  _cStart_fun_body
  rename_i _ _ _ _ arg
  irename: (IstFull («Σ» := «Σ») STATE) => IST
  unfold MemI.load
  letI cMaskPassTake :
      (X : Type (g+2)) →
        CMaskPass (MemA.mask («Σ» := «Σ»))
          (subevent (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X
            (coreE.Take X)) := fun X =>
    { eq := by
        simp [MemA.mask, msk_scp, CFilter.msk_filter_in, msk_true,
          SB.msk_default, subevent_core_cris_eq] }
  letI cMaskPassAssume :
      (P : iProp «Σ») →
        CMaskPass (MemA.mask («Σ» := «Σ»))
          (subevent (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ»)
            EventUnit.{g+1} (agE.Assume P)) := fun P =>
    { eq := by
        simp [MemA.mask, msk_scp, CFilter.msk_filter_in, msk_true,
          SB.msk_default, subevent_ag_cris_eq] }
  wstep_s
  iintro %m
  rcases m with ⟨blk, ofs, q, v⟩
  wstep_s
  iintro %varg
  wstep_s
  iintro ASM
  iunfold MemA.load, fspec_simple, fspec_mk in ASM
  icases ASM with ⟨Hvarg, Hpt⟩
  ipure Hvarg
  rw [Hvarg]
  icases Hpt with ⟨Harg, Hpt⟩
  ipure Harg
  rw [Harg]
  iunfold IstFull, Ist in IST
  icases IST as (mem_tgt mem_src) ⟨MEM, HINV, HBupd⟩
  ipure HINV
  rcases HINV with ⟨Hsim, Hwf⟩
  imod HBupd as B
  letI cMaskPassSGetMem :
      CMaskPass (MemI.mask («Σ» := «Σ»))
        (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
          Any.t.{g+1} (pgE.SGet MemI.v_mem)) :=
    { eq := by
        simp [MemI.mask, MemI.scopes, MemI.v_mem, msk_real, msk_scp,
          SB.msk_default, subevent_pg_cris_eq]
        exact bool_decide_eq_true_2 True True.intro }
  letI hArgs : COptionNorm (pargs [Tptr] [Vptr (blk, ofs)])
      (some (ULift.up (blk, ofs))) := ⟨rfl⟩
  cStepsT
  rw [hArgs.eq]
  cStepsT
  iexists (((mem_tgt : Mem.t.{g+1})↑) : Any.t.{g+1})
  isplitl [MEM]
  · iexact MEM
  iintro MEM
  cStepsT
  icases +keep (mem_ra_lookup (α := α) (β := β)
      (mem_s := mem_src) (mem_t := mem_tgt) (b := blk) (ofs := ofs)
      (q := q) (v := v) (SIM := Hsim)) $$ [B Hpt] with %Hlu
  · isplitl [B]
    · iexact B
    · iexact Hpt
  rcases Hlu with ⟨HsrcCell, Hcnt⟩
  letI hLoad : COptionNorm (Mem.load mem_tgt (blk, ofs)) (some v) :=
    ⟨by simp [Mem.load, Hcnt]⟩
  cStepsT
  rw [hLoad.eq]
  cStepsT
  cStepsS
  cForceS ((v↑) : Any.t.{g+1})
  cForceS ((v↑) : Any.t.{g+1})
  cNormS
  iapply wsim_guarantee_src
  isplitl [Hpt]
  · iunfold MemA.load, fspec_simple, fspec_mk
    isimpl
    iframe
    ipure_intro
    constructor <;> rfl
  · cNormS
    cNormT
    iapply wsim_ret
    iunfold ist_with_eq
    isplitl []
    · ipure_intro
      rfl
    · iunfold IstFull, Ist
      iexists mem_tgt
      iexists mem_src
      isplitl [MEM]
      · iexact MEM
      isplitl []
      · ipure_intro
        exact ⟨Hsim, Hwf⟩
      · imodintro
        iexact B

@[rocq_alias MemIA.simF_store]
theorem simF_store [STATE : stateGS «Σ»] :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (ctx := contextuality.open)
      (Ks := SRC (Γ := Γ) (α := α) (β := β) (τ := τ) sp)
      (Kt := TGT (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) genv)
      (Ist := IstFull («Σ» := «Σ») STATE)
      (fname.funid (fn_name MemHdr.store.{g+1})) := by
  iunfold ISim.sim_fun
  iintro %WFS %WFT %fl_src %EXTS %fl_tgt %EXTT %fs %Hfs
  unfold SRC CRIS.MemA.t at EXTS
  rw [ISim.fnsem_ext_weaken EXTS (smod_sandbox_lookup_of_fnsems
    (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) sp
    (MemA.smod («Σ» := «Σ»)) (h := by rfl))] at Hfs
  cases Hfs
  iexists (SB.sandbox_body
    (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ») (MemI.mask («Σ» := «Σ»),
        (none, cfunU (E := crisE.{g+1} «Σ») MemHdr.store.{g+1} MemI.store))))
  isplitl []
  · ipure_intro
    apply ISim.fnsem_ext_weaken EXTT
    exact smod_sandbox_lookup_of_fnsems
      (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ») (MemI.smod («Σ» := «Σ») genv)
      (h := memI_fnsems_lookup_store («Σ» := «Σ») (α := α))
  _cStart_fun_body
  rename_i _ _ _ _ arg
  irename: (IstFull («Σ» := «Σ») STATE) => IST
  unfold MemI.store
  letI cMaskPassTake :
      (X : Type (g+2)) →
        CMaskPass (MemA.mask («Σ» := «Σ»))
          (subevent (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X
            (coreE.Take X)) := fun X =>
    { eq := by
        simp [MemA.mask, msk_scp, CFilter.msk_filter_in, msk_true,
          SB.msk_default, subevent_core_cris_eq] }
  letI cMaskPassAssume :
      (P : iProp «Σ») →
        CMaskPass (MemA.mask («Σ» := «Σ»))
          (subevent (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ»)
            EventUnit.{g+1} (agE.Assume P)) := fun P =>
    { eq := by
        simp [MemA.mask, msk_scp, CFilter.msk_filter_in, msk_true,
          SB.msk_default, subevent_ag_cris_eq] }
  wstep_s
  iintro %m
  rcases m with ⟨blk, rest⟩
  rcases rest with ⟨ofs, rest⟩
  rcases rest with ⟨vOld, vNew⟩
  wstep_s
  iintro %varg
  wstep_s
  iintro ASM
  iunfold MemA.store, fspec_simple, fspec_mk in ASM
  icases ASM with ⟨Hvarg, Hpt⟩
  ipure Hvarg
  rw [Hvarg]
  icases Hpt with ⟨Harg, Hpt⟩
  ipure Harg
  rw [Harg]
  iunfold IstFull, Ist in IST
  icases IST as (mem_tgt mem_src) ⟨MEM, HINV, HBupd⟩
  ipure HINV
  rcases HINV with ⟨Hsim, Hwf⟩
  imod HBupd as B
  letI cMaskPassSGetMem :
      CMaskPass (MemI.mask («Σ» := «Σ»))
        (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
          Any.t.{g+1} (pgE.SGet MemI.v_mem)) :=
    { eq := by
        simp [MemI.mask, MemI.scopes, MemI.v_mem, msk_real, msk_scp,
          SB.msk_default, subevent_pg_cris_eq]
        exact bool_decide_eq_true_2 True True.intro }
  letI cMaskPassSPutMem :
      (v' : Any.t.{g+1}) →
        CMaskPass (MemI.mask («Σ» := «Σ»))
          (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
            EventUnit.{g+1} (pgE.SPut MemI.v_mem v')) := fun v' =>
    { eq := by
        simp [MemI.mask, MemI.scopes, MemI.v_mem, msk_real, msk_scp,
          SB.msk_default, subevent_pg_cris_eq]
        exact bool_decide_eq_true_2 True True.intro }
  letI hArgs : COptionNorm (pargs [Tptr, Tuntyped] [Vptr (blk, ofs), vNew])
      (some (ULift.up (blk, ofs), vNew)) := ⟨rfl⟩
  cStepsS
  cStepsT
  rw [hArgs.eq]
  cStepsT
  iexists (((mem_tgt : Mem.t.{g+1})↑) : Any.t.{g+1})
  isplitl [MEM]
  · iexact MEM
  iintro MEM
  cStepsT
  icases +keep (mem_ra_lookup (α := α) (β := β)
      (mem_s := mem_src) (mem_t := mem_tgt) (b := blk) (ofs := ofs)
      (q := (1 : Qp)) (v := vOld) (SIM := Hsim)) $$ [B Hpt] with %Hlu
  · isplitl [B]
    · iexact B
    · iexact Hpt
  rcases Hlu with ⟨HsrcCell, Hcnt⟩
  let mem_tgt1 : Mem.t.{g+1} :=
    { cnts := fun b' ofs' =>
        if blk = b' ∧ ofs = ofs' then some vNew else mem_tgt.cnts b' ofs'
      nb := mem_tgt.nb }
  letI hStore : COptionNorm (Mem.store mem_tgt (blk, ofs) vNew) (some mem_tgt1) :=
    ⟨by simp [Mem.store, mem_tgt1, Hcnt]⟩
  cStepsT
  rw [hStore.eq]
  cStepsT
  iexists (((mem_tgt : Mem.t.{g+1})↑) : Any.t.{g+1})
  isplitl [MEM]
  · iexact MEM
  iintro MEM
  cStepsT
  ihave Hupd := mem_ra_update (α := α) (β := β)
    vNew vOld mem_src mem_tgt blk ofs Hsim
  ihave Hupd := Hupd $$ [B Hpt]
  · isplitl [B]
    · iexact B
    · iexact Hpt
  · imod Hupd as Hupd
    icases Hupd with ⟨B, Hpt⟩
    cForceS (((Vint (Int.ofNat 0) : val.{g+1})↑) : Any.t.{g+1})
    cNormS
    cForceS (((Vint (Int.ofNat 0) : val.{g+1})↑) : Any.t.{g+1})
    cNormS
    iapply wsim_guarantee_src
    isplitl [Hpt]
    · iunfold MemA.store, fspec_simple, fspec_mk
      isplitl []
      · ipure_intro
        rfl
      · isplitl [Hpt]
        · iexact Hpt
        · ipure_intro
          rfl
    · cNormS
      have HsimStore : sim_mem
          (mem_ra_upd mem_src blk ofs
            (some (DFracAgree.mk (DFrac.own (1 : Qp)) vNew))) mem_tgt1 := by
        intro b0 ofs0
        by_cases hb : blk = b0
        · subst b0
          by_cases ho : ofs = ofs0
          · subst ofs0
            right
            refine ⟨vNew, ?_, ?_⟩
            · simp [mem_ra_upd]
            · simp [mem_tgt1]
          · have Hold := Hsim blk ofs0
            have HsrcNe : mem_ra_upd mem_src blk ofs
                (some (DFracAgree.mk (DFrac.own (1 : Qp)) vNew)) blk ofs0 =
                mem_src blk ofs0 := by
              simp [mem_ra_upd, ho]
            have HtgtNe : mem_tgt1.cnts blk ofs0 = mem_tgt.cnts blk ofs0 := by
              simp [mem_tgt1, ho]
            rcases Hold with Hnone | Hsome
            · left
              constructor
              · rw [HsrcNe]
                exact Hnone.1
              · rw [HtgtNe]
                exact Hnone.2
            · rcases Hsome with ⟨v0, Hsrc0, Htgt0⟩
              right
              exact ⟨v0, by rw [HsrcNe]; exact Hsrc0, by rw [HtgtNe]; exact Htgt0⟩
        · have Hold := Hsim b0 ofs0
          have HsrcNe : mem_ra_upd mem_src blk ofs
              (some (DFracAgree.mk (DFrac.own (1 : Qp)) vNew)) b0 ofs0 =
              mem_src b0 ofs0 := by
            simp [mem_ra_upd, hb]
          have HtgtNe : mem_tgt1.cnts b0 ofs0 = mem_tgt.cnts b0 ofs0 := by
            simp [mem_tgt1, hb]
          rcases Hold with Hnone | Hsome
          · left
            constructor
            · rw [HsrcNe]
              exact Hnone.1
            · rw [HtgtNe]
              exact Hnone.2
          · rcases Hsome with ⟨v0, Hsrc0, Htgt0⟩
            right
            exact ⟨v0, by rw [HsrcNe]; exact Hsrc0, by rw [HtgtNe]; exact Htgt0⟩
      have HwfStore : mem_wf mem_tgt1 := by
        intro b0 ofs0 v0 Hload
        by_cases hb : blk = b0
        · subst b0
          by_cases ho : ofs = ofs0
          · subst ofs0
            exact Hwf blk ofs vOld Hcnt
          · have Hload0 : mem_tgt.cnts blk ofs0 = some v0 := by
              simpa [mem_tgt1, update, ho] using Hload
            exact Hwf blk ofs0 v0 Hload0
        · have Hload0 : mem_tgt.cnts b0 ofs0 = some v0 := by
            simpa [mem_tgt1, update, hb] using Hload
          exact Hwf b0 ofs0 v0 Hload0
      iapply wsim_ret
      iunfold ist_with_eq
      isplitl []
      · ipure_intro
        rfl
      · iunfold IstFull, Ist
        iexists mem_tgt1
        iexists (mem_ra_upd mem_src blk ofs
          (some (DFracAgree.mk (DFrac.own (1 : Qp)) vNew)))
        isplitl [MEM]
        · iexact MEM
        isplitl []
        · ipure_intro
          exact ⟨HsimStore, HwfStore⟩
        · imodintro
          iexact B

@[rocq_alias MemIA.simF_cmp]
theorem simF_cmp [STATE : stateGS «Σ»] :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (ctx := contextuality.open)
      (Ks := SRC (Γ := Γ) (α := α) (β := β) (τ := τ) sp)
      (Kt := TGT (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) genv)
      (Ist := IstFull («Σ» := «Σ») STATE)
      (fname.funid (fn_name MemHdr.cmp.{g+1})) := by
  iunfold ISim.sim_fun
  iintro %WFS %WFT %fl_src %EXTS %fl_tgt %EXTT %fs %Hfs
  unfold SRC CRIS.MemA.t at EXTS
  rw [ISim.fnsem_ext_weaken EXTS (smod_sandbox_lookup_of_fnsems
    (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) sp
    (MemA.smod («Σ» := «Σ»)) (h := by rfl))] at Hfs
  cases Hfs
  iexists (SB.sandbox_body
    (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ») (MemI.mask («Σ» := «Σ»),
        (none, cfunU (E := crisE.{g+1} «Σ») MemHdr.cmp.{g+1} MemI.cmp))))
  isplitl []
  · ipure_intro
    apply ISim.fnsem_ext_weaken EXTT
    exact smod_sandbox_lookup_of_fnsems
      (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ») (MemI.smod («Σ» := «Σ») genv)
      (h := memI_fnsems_lookup_cmp («Σ» := «Σ») (α := α))
  _cStart_fun_body
  rename_i _ _ _ _ arg
  irename: (IstFull («Σ» := «Σ») STATE) => IST
  unfold MemI.cmp
  letI cMaskPassTake :
      (X : Type (g+2)) →
        CMaskPass (MemA.mask («Σ» := «Σ»))
          (subevent (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X
            (coreE.Take X)) := fun X =>
    { eq := by
        simp [MemA.mask, msk_scp, CFilter.msk_filter_in, msk_true,
          SB.msk_default, subevent_core_cris_eq] }
  letI cMaskPassAssume :
      (P : iProp «Σ») →
        CMaskPass (MemA.mask («Σ» := «Σ»))
          (subevent (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ»)
            EventUnit.{g+1} (agE.Assume P)) := fun P =>
    { eq := by
        simp [MemA.mask, msk_scp, CFilter.msk_filter_in, msk_true,
          SB.msk_default, subevent_ag_cris_eq] }
  wstep_s
  iintro %m
  rcases m with ⟨vOld, vNew, succ, E⟩
  wstep_s
  iintro %varg
  wstep_s
  iintro ASM
  iunfold MemA.cmp, fspec_simple, fspec_mk in ASM
  icases ASM with ⟨Hvarg, Hrest⟩
  ipure Hvarg
  rw [Hvarg]
  icases Hrest with ⟨HargCmp, HE, Hopen⟩
  ipure HargCmp
  rcases HargCmp with ⟨Harg, Hcmp⟩
  rw [Harg]
  iunfold IstFull, Ist in IST
  icases IST as (mem_tgt mem_src) ⟨MEM, HINV, HBupd⟩
  ipure HINV
  rcases HINV with ⟨Hsim, Hwf⟩
  imod HBupd as B
  letI cMaskPassSGetMem :
      CMaskPass (MemI.mask («Σ» := «Σ»))
        (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
          Any.t.{g+1} (pgE.SGet MemI.v_mem)) :=
    { eq := by
        simp [MemI.mask, MemI.scopes, MemI.v_mem, msk_real, msk_scp,
          SB.msk_default, subevent_pg_cris_eq]
        exact bool_decide_eq_true_2 True True.intro }
  letI hArgs : COptionNorm (pargs [Tuntyped, Tuntyped] [vOld, vNew])
      (some (vOld, vNew)) := ⟨rfl⟩
  cStepsT
  rw [hArgs.eq]
  cStepsT
  iexists (((mem_tgt : Mem.t.{g+1})↑) : Any.t.{g+1})
  isplitl [MEM]
  · iexact MEM
  iintro MEM
  cStepsT
  ihave Hopened := Hopen $$ HE
  imod Hopened as Hopened
  icases Hopened as (q0 q1 v0 v1) Hopened
  icases Hopened with ⟨C1, C2, Hclose⟩
  icases +keep (mem_ra_cmp (α := α) (β := β)
      (mem_s := mem_src) (mem_t := mem_tgt)
      (p0 := vOld) (q0 := q0) (v0 := v0)
      (p1 := vNew) (q1 := q1) (v1 := v1)
      (succ := succ) (SIM := Hsim) Hcmp) $$ [B C1 C2] with %Hvcmp
  · isplitl [B]
    · iexact B
    · isplitl [C1]
      · iexact C1
      · iexact C2
  ihave HEclosed := Hclose $$ [C1 C2]
  · isplitl [C1]
    · iexact C1
    · iexact C2
  · imod HEclosed as HE
    letI hCmp : COptionNorm (Mem.vcmp mem_tgt vOld vNew)
        (some (decide (succ = 1))) := ⟨Hvcmp⟩
    cStepsT
    rw [hCmp.eq]
    cStepsT
    have HretVal := compare_val_succ_bool vOld vNew succ Hcmp
    cForceS (((Vint succ : val.{g+1})↑) : Any.t.{g+1})
    cForceS (((Vint succ : val.{g+1})↑) : Any.t.{g+1})
    iapply wsim_guarantee_src
    isplitl [HE]
    · iunfold MemA.cmp, fspec_simple, fspec_mk
      isplitl []
      · ipure_intro
        rfl
      · isplitl []
        · ipure_intro
          rfl
        · iexact HE
    · cNormS
      iapply wsim_ret
      iunfold ist_with_eq
      isplitl []
      · ipure_intro
        exact congrArg (fun v : val.{g+1} => ((v↑) : Any.t.{g+1})) HretVal.symm
      · iunfold IstFull, Ist
        iexists mem_tgt
        iexists mem_src
        isplitl [MEM]
        · iexact MEM
        isplitl []
        · ipure_intro
          exact ⟨Hsim, Hwf⟩
        · imodintro
          iexact B

set_option maxHeartbeats 2000000 in
@[rocq_alias MemIA.simF_cas]
theorem simF_cas [STATE : stateGS «Σ»] :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (ctx := contextuality.open)
      (Ks := SRC (Γ := Γ) (α := α) (β := β) (τ := τ) sp)
      (Kt := TGT (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (τ := τ) genv)
      (Ist := IstFull («Σ» := «Σ») STATE)
      (fname.funid (fn_name MemHdr.cas.{g+1})) := by
  iunfold ISim.sim_fun
  iintro %WFS %WFT %fl_src %EXTS %fl_tgt %EXTT %fs %Hfs
  unfold SRC CRIS.MemA.t at EXTS
  rw [ISim.fnsem_ext_weaken EXTS (smod_sandbox_lookup_of_fnsems
    (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) sp
    (MemA.smod («Σ» := «Σ»)) (h := by rfl))] at Hfs
  cases Hfs
  iexists (SB.sandbox_body
    (SMod.fnsem_to_mod (Γ := Γ) (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ») (MemI.mask («Σ» := «Σ»),
        (none, cfunU (E := crisE.{g+1} «Σ») MemHdr.cas.{g+1} MemI.cas))))
  isplitl []
  · ipure_intro
    apply ISim.fnsem_ext_weaken EXTT
    exact smod_sandbox_lookup_of_fnsems
      (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ») (MemI.smod («Σ» := «Σ») genv)
      (h := memI_fnsems_lookup_cas («Σ» := «Σ») (α := α))
  _cStart_fun_body
  rename_i _ _ _ _ arg
  irename: (IstFull («Σ» := «Σ») STATE) => IST
  unfold MemI.cas
  letI cMaskPassTake :
      (X : Type (g+2)) →
        CMaskPass (MemA.mask («Σ» := «Σ»))
          (subevent (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») X
            (coreE.Take X)) := fun X =>
    { eq := by
        simp [MemA.mask, msk_scp, CFilter.msk_filter_in, msk_true,
          SB.msk_default, subevent_core_cris_eq] }
  letI cMaskPassAssume :
      (P : iProp «Σ») →
        CMaskPass (MemA.mask («Σ» := «Σ»))
          (subevent (E := agE.{g+1} «Σ») (F := crisE.{g+1} «Σ»)
            EventUnit.{g+1} (agE.Assume P)) := fun P =>
    { eq := by
        simp [MemA.mask, msk_scp, CFilter.msk_filter_in, msk_true,
          SB.msk_default, subevent_ag_cris_eq] }
  wstep_s
  iintro %m
  rcases m with ⟨blk, rest⟩
  rcases rest with ⟨ofs, rest⟩
  rcases rest with ⟨vCur, rest⟩
  rcases rest with ⟨vOld, rest⟩
  rcases rest with ⟨vNew, rest⟩
  rcases rest with ⟨succ, E⟩
  wstep_s
  iintro %varg
  wstep_s
  iintro ASM
  iunfold MemA.cas, fspec_simple, fspec_mk in ASM
  icases ASM with ⟨Hvarg, Hrest⟩
  ipure Hvarg
  rw [Hvarg]
  icases Hrest with ⟨HargCmp, Hpt, HE, Hopen⟩
  ipure HargCmp
  rcases HargCmp with ⟨Harg, Hcmp⟩
  rw [Harg]
  iunfold IstFull, Ist in IST
  icases IST as (mem_tgt mem_src) ⟨MEM, HINV, HBupd⟩
  ipure HINV
  rcases HINV with ⟨Hsim, Hwf⟩
  imod HBupd as B
  cStepsT
  icases +keep (mem_ra_lookup (α := α) (β := β)
      (mem_s := mem_src) (mem_t := mem_tgt) (b := blk) (ofs := ofs)
      (q := (1 : Qp)) (v := vCur) (SIM := Hsim)) $$ [B Hpt] with %Hlu
  · isplitl [B]
    · iexact B
    · iexact Hpt
  rcases Hlu with ⟨HsrcCell, Hcnt⟩
  ihave Hopened := Hopen $$ HE
  imod Hopened as Hopened
  icases Hopened as (q0 q1 v0 v1) Hopened
  icases Hopened with ⟨C1, C2, Hclose⟩
  icases +keep (mem_ra_cmp (α := α) (β := β)
      (mem_s := mem_src) (mem_t := mem_tgt)
      (p0 := vCur) (q0 := q0) (v0 := v0)
      (p1 := vOld) (q1 := q1) (v1 := v1)
      (succ := succ) (SIM := Hsim) Hcmp) $$ [B C1 C2] with %Hvcmp
  · isplitl [B]
    · iexact B
    · isplitl [C1]
      · iexact C1
      · iexact C2
  ihave HEclosed := Hclose $$ [C1 C2]
  · isplitl [C1]
    · iexact C1
    · iexact C2
  · imod HEclosed as HE
    letI cNormHoareCallNone :
        (fn : String) → (arg : Any.t.{g+1}) →
          CProgNormT
            (SModTr.HoareCall («Σ» := «Σ»)
              (none : Option (fspec_rel.{g+1} «Σ»)) none fn arg)
            (SModTr.triggerCall («Σ» := «Σ») fn arg) :=
      fun fn arg => { eq := by rfl }
    letI hArgs : COptionNorm
        (pargs [Tptr, Tuntyped, Tuntyped] [Vptr (blk, ofs), vOld, vNew])
        (some (ULift.up (blk, ofs), vOld, vNew)) := ⟨rfl⟩
    cStepsT
    letI cMaskPassCallLoad :
        CMaskPass (MemI.mask («Σ» := «Σ»))
          (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
            Any.t.{g+1}
            (callE.Call (fn_name MemHdr.load.{g+1})
              ((([Vptr (blk, ofs)] : List val.{g+1})↑) : Any.t.{g+1}))) :=
      { eq := by
          simp [MemI.mask, CFilter.msk_filter_in, msk_real, msk_scp,
            msk_true, SB.msk_default, subevent_call_cris_eq]
          exact bool_decide_eq_true_2 _ memHdr_exports_load }
    letI cMaskPassSGetMem :
        CMaskPass (MemI.mask («Σ» := «Σ»))
          (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
            Any.t.{g+1} (pgE.SGet MemI.v_mem)) :=
      { eq := by
          simp [MemI.mask, MemI.scopes, MemI.v_mem, msk_real, msk_scp,
            SB.msk_default, subevent_pg_cris_eq]
          exact bool_decide_eq_true_2 True True.intro }
    letI hLoadArgs : COptionNorm (pargs [Tptr] [Vptr (blk, ofs)])
        (some (ULift.up (blk, ofs))) := ⟨rfl⟩
    letI hLoad : COptionNorm (Mem.load mem_tgt (blk, ofs)) (some vCur) :=
      ⟨by simp [Mem.load, Hcnt]⟩
    unfold ccallU
    cNormT
    rw [hArgs.eq]
    cStepsT
    have hEmptySp :
        (∅ : specmap.{g+1} «Σ»).1 =
          (∅ : GMap fname (fspec_rel.{g+1} «Σ»)) := by
      rfl
    rw [hEmptySp, Iris.Std.lookup_empty]
    have HinlineLoad := ISim.fnsem_ext_weaken EXTT (smod_sandbox_lookup_of_fnsems
      (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ») (MemI.smod («Σ» := «Σ») genv)
      (h := memI_fnsems_lookup_load («Σ» := «Σ») (α := α)))
    cInlineT
    unfold SMod.fnsem_to_mod SModTr.trans_fnsem SModTr.HoareFun cfunU
    cStepsT
    unfold MemI.load
    cStepsT
    rw [hLoadArgs.eq]
    cStepsT
    iexists (((mem_tgt : Mem.t.{g+1})↑) : Any.t.{g+1})
    isplitl [MEM]
    · iexact MEM
    iintro MEM
    cStepsT
    rw [hLoad.eq]
    cStepsT
    letI cMaskPassCallCmp :
        CMaskPass (MemI.mask («Σ» := «Σ»))
          (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
            Any.t.{g+1}
            (callE.Call (fn_name MemHdr.cmp.{g+1})
              ((([vCur, vOld] : List val.{g+1})↑) : Any.t.{g+1}))) :=
      { eq := by
          simp [MemI.mask, CFilter.msk_filter_in, msk_real, msk_scp,
            msk_true, SB.msk_default, subevent_call_cris_eq]
          exact bool_decide_eq_true_2 _ memHdr_exports_cmp }
    letI hCmpArgs : COptionNorm (pargs [Tuntyped, Tuntyped] [vCur, vOld])
        (some (vCur, vOld)) := ⟨rfl⟩
    letI hCmp : COptionNorm (Mem.vcmp mem_tgt vCur vOld)
        (some (decide (succ = 1))) := ⟨Hvcmp⟩
    rw [hEmptySp, Iris.Std.lookup_empty]
    have HinlineCmp := ISim.fnsem_ext_weaken EXTT (smod_sandbox_lookup_of_fnsems
      (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
      (∅ : specmap.{g+1} «Σ») (MemI.smod («Σ» := «Σ») genv)
      (h := memI_fnsems_lookup_cmp («Σ» := «Σ») (α := α)))
    cInlineT
    unfold SMod.fnsem_to_mod SModTr.trans_fnsem SModTr.HoareFun cfunU
    cStepsT
    unfold MemI.cmp
    cStepsT
    rw [hCmpArgs.eq]
    cStepsT
    iexists (((mem_tgt : Mem.t.{g+1})↑) : Any.t.{g+1})
    isplitl [MEM]
    · iexact MEM
    iintro MEM
    cStepsT
    rw [hCmp.eq]
    cStepsT
    have HretVal :
        (Vint (if decide (succ = 1) then 1 else 0) : val.{g+1}) = Vint succ :=
      compare_val_succ_bool vCur vOld succ Hcmp
    rw [HretVal]
    by_cases Hsucc : succ = 1
    · subst succ
      letI cMaskPassCallStore :
          CMaskPass (MemI.mask («Σ» := «Σ»))
            (subevent (E := callE.{g+1}) (F := crisE.{g+1} «Σ»)
              Any.t.{g+1}
              (callE.Call (fn_name MemHdr.store.{g+1})
                ((([Vptr (blk, ofs), vNew] : List val.{g+1})↑) : Any.t.{g+1}))) :=
        { eq := by
            simp [MemI.mask, CFilter.msk_filter_in, msk_real, msk_scp,
              msk_true, SB.msk_default, subevent_call_cris_eq]
            exact bool_decide_eq_true_2 _ memHdr_exports_store }
      simp only [ite_eq_left rfl, ite_true]
      rw [SRed.vis_call, SBRed.tau, itreeS.bind_tau]
      iapply wsim_tau_tgt
      rw [hEmptySp, Iris.Std.lookup_empty]
      have HinlineStore := ISim.fnsem_ext_weaken EXTT (smod_sandbox_lookup_of_fnsems
        (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
        (∅ : specmap.{g+1} «Σ») (MemI.smod («Σ» := «Σ») genv)
        (h := memI_fnsems_lookup_store («Σ» := «Σ») (α := α)))
      cInlineT
      unfold SMod.fnsem_to_mod SModTr.trans_fnsem SModTr.HoareFun cfunU
      cStepsT
      let mem_tgt1 : Mem.t.{g+1} :=
        { cnts := fun b' ofs' =>
            if blk = b' ∧ ofs = ofs' then some vNew else mem_tgt.cnts b' ofs'
          nb := mem_tgt.nb }
      letI cMaskPassSPutMem :
          (v' : Any.t.{g+1}) →
            CMaskPass (MemI.mask («Σ» := «Σ»))
              (subevent (E := pgE.{g+1}) (F := crisE.{g+1} «Σ»)
                EventUnit.{g+1} (pgE.SPut MemI.v_mem v')) := fun v' =>
        { eq := by
            simp [MemI.mask, MemI.scopes, MemI.v_mem, msk_real, msk_scp,
              SB.msk_default, subevent_pg_cris_eq]
            exact bool_decide_eq_true_2 True True.intro }
      letI hStoreArgs : COptionNorm (pargs [Tptr, Tuntyped] [Vptr (blk, ofs), vNew])
          (some (ULift.up (blk, ofs), vNew)) := ⟨rfl⟩
      letI hStore : COptionNorm (Mem.store mem_tgt (blk, ofs) vNew) (some mem_tgt1) :=
        ⟨by simp [Mem.store, mem_tgt1, Hcnt]⟩
      unfold MemI.store
      cStepsT
      rw [hStoreArgs.eq]
      cStepsT
      iexists (((mem_tgt : Mem.t.{g+1})↑) : Any.t.{g+1})
      isplitl [MEM]
      · iexact MEM
      iintro MEM
      cStepsT
      rw [hStore.eq]
      cStepsT
      iexists (((mem_tgt : Mem.t.{g+1})↑) : Any.t.{g+1})
      isplitl [MEM]
      · iexact MEM
      iintro MEM
      cStepsT
      ihave Hupd := mem_ra_update (α := α) (β := β)
        vNew vCur mem_src mem_tgt blk ofs Hsim
      ihave Hupd := Hupd $$ [B Hpt]
      · isplitl [B]
        · iexact B
        · iexact Hpt
      · imod Hupd as Hupd
        icases Hupd with ⟨B, Hpt⟩
        cForceS (((vCur↑) : Any.t.{g+1}))
        cNormS
        cForceS (((vCur↑) : Any.t.{g+1}))
        cNormS
        iapply wsim_guarantee_src
        isplitl [Hpt HE]
        · iunfold MemA.cas, fspec_simple, fspec_mk
          isplitl []
          · ipure_intro
            rfl
          · isplitl []
            · ipure_intro
              rfl
            · isplitl [Hpt]
              · isimp only [ite_true]
                iexact Hpt
              · iexact HE
        · cNormS
          cNormT
          have HsimStore : sim_mem
              (mem_ra_upd mem_src blk ofs
                (some (DFracAgree.mk (DFrac.own (1 : Qp)) vNew))) mem_tgt1 := by
            intro b0 ofs0
            by_cases hb : blk = b0
            · subst b0
              by_cases ho : ofs = ofs0
              · subst ofs0
                right
                refine ⟨vNew, ?_, ?_⟩
                · simp [mem_ra_upd]
                · simp [mem_tgt1]
              · have Hold := Hsim blk ofs0
                have HsrcNe : mem_ra_upd mem_src blk ofs
                    (some (DFracAgree.mk (DFrac.own (1 : Qp)) vNew)) blk ofs0 =
                    mem_src blk ofs0 := by
                  simp [mem_ra_upd, ho]
                have HtgtNe : mem_tgt1.cnts blk ofs0 = mem_tgt.cnts blk ofs0 := by
                  simp [mem_tgt1, ho]
                rcases Hold with Hnone | Hsome
                · left
                  constructor
                  · rw [HsrcNe]
                    exact Hnone.1
                  · rw [HtgtNe]
                    exact Hnone.2
                · rcases Hsome with ⟨v0, Hsrc0, Htgt0⟩
                  right
                  exact ⟨v0, by rw [HsrcNe]; exact Hsrc0, by rw [HtgtNe]; exact Htgt0⟩
            · have Hold := Hsim b0 ofs0
              have HsrcNe : mem_ra_upd mem_src blk ofs
                  (some (DFracAgree.mk (DFrac.own (1 : Qp)) vNew)) b0 ofs0 =
                  mem_src b0 ofs0 := by
                simp [mem_ra_upd, hb]
              have HtgtNe : mem_tgt1.cnts b0 ofs0 = mem_tgt.cnts b0 ofs0 := by
                simp [mem_tgt1, hb]
              rcases Hold with Hnone | Hsome
              · left
                constructor
                · rw [HsrcNe]
                  exact Hnone.1
                · rw [HtgtNe]
                  exact Hnone.2
              · rcases Hsome with ⟨v0, Hsrc0, Htgt0⟩
                right
                exact ⟨v0, by rw [HsrcNe]; exact Hsrc0, by rw [HtgtNe]; exact Htgt0⟩
          have HwfStore : mem_wf mem_tgt1 := by
            intro b0 ofs0 v0 Hload
            by_cases hb : blk = b0
            · subst b0
              by_cases ho : ofs = ofs0
              · subst ofs0
                exact Hwf blk ofs vCur Hcnt
              · have Hload0 : mem_tgt.cnts blk ofs0 = some v0 := by
                  simpa [mem_tgt1, update, ho] using Hload
                exact Hwf blk ofs0 v0 Hload0
            · have Hload0 : mem_tgt.cnts b0 ofs0 = some v0 := by
                simpa [mem_tgt1, update, hb] using Hload
              exact Hwf b0 ofs0 v0 Hload0
          iapply wsim_ret
          iunfold ist_with_eq
          isplitl []
          · ipure_intro
            rfl
          · iunfold IstFull, Ist
            iexists mem_tgt1
            iexists (mem_ra_upd mem_src blk ofs
              (some (DFracAgree.mk (DFrac.own (1 : Qp)) vNew)))
            isplitl [MEM]
            · iexact MEM
            isplitl []
            · ipure_intro
              exact ⟨HsimStore, HwfStore⟩
            · imodintro
              iexact B
    · simp only [val.Vint.injEq, Hsucc, ite_false]
      simp only [SRed.ret, SBRed.ret, itreeS.bind_ret_l]
      cForceS (((vCur↑) : Any.t.{g+1}))
      cNormS
      cForceS (((vCur↑) : Any.t.{g+1}))
      cNormS
      iapply wsim_guarantee_src
      isplitl [Hpt HE]
      · iunfold MemA.cas, fspec_simple, fspec_mk
        isplitl []
        · ipure_intro
          rfl
        · isplitl []
          · ipure_intro
            rfl
          · isplitl [Hpt]
            · isimp only [Hsucc, if_false]
              iexact Hpt
            · iexact HE
      · cNormS
        iapply wsim_ret
        iunfold ist_with_eq
        isplitl []
        · ipure_intro
          rfl
        · iunfold IstFull, Ist
          iexists mem_tgt
          iexists mem_src
          isplitl [MEM]
          · iexact MEM
          isplitl []
          · ipure_intro
            exact ⟨Hsim, Hwf⟩
          · imodintro
            iexact B

omit α in
private theorem sim_mem_load_mem (genv : GEnv.t.{g+1}) :
    sim_mem
      (fun blk ofs =>
        match mem_init_val genv blk ofs with
        | some gv => some (DFracAgree.mk (DFrac.own (1 : Qp)) (Vint gv.down))
        | none => none)
      (Mem.load_mem.{g+1} genv) := by
  intro blk ofs
  unfold mem_init_val Mem.load_mem
  cases hget : genv[blk]? with
  | none =>
      simp [hget]
  | some entry =>
      rcases entry with ⟨sym, gd⟩
      simp [hget]
      cases hgd : Any.downcast (T := gdef.{g+1}) gd with
      | none =>
          simp
      | some gdv =>
          cases gdv with
          | Gfun =>
              simp
          | Gvar gv =>
              by_cases hofs : ofs = 0
              · subst ofs
                simp
              · simp [hofs]

omit α in
private theorem mem_wf_load_mem (genv : GEnv.t.{g+1}) :
    mem_wf (Mem.load_mem.{g+1} genv) := by
  intro blk ofs v Hload
  unfold Mem.load_mem at Hload ⊢
  cases hget : genv[blk]? with
  | none =>
      simp [hget] at Hload
  | some entry =>
      exact (List.getElem?_eq_some_iff.mp hget).1

@[rocq_alias MemIA.sim]
theorem sim :
    CRIS.MemA.init_cond («Σ» := «Σ») genv ⊢@{iProp «Σ»}
      ISim.t (Γ := Γ) (α := α) (β := β) contextuality.open
        (SRC (Γ := Γ) (α := α) (β := β) (τ := τ) sp)
        (TGT (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) genv) := by
  iintro INIT
  iunfold ISim.t
  iintro %STATE
  iexists (IstFull («Σ» := «Σ») STATE)
  isplitl [INIT]
  · iunfold ISim.init_ist
    iintro %Hwf
    isplitl []
    · ipure_intro
      exact List.Subperm.refl _
    · iintro SRC TGT
      ihave ⟨%ov, ⟨%Hmem, ⟨MEM, _⟩⟩⟩ :=
        state_init_tgt_acc _ _ MemI.v_mem (by
          simp [TGT, MemI.t, SMod.to_mod, Mod.scopes, SMod.scopes,
            MemI.smod, MemI.v_mem, MemI.scopes, sf]) $$ TGT
      simp [TGT, MemI.t, SMod.to_mod, Mod.initial_st, SMod.initial_st,
        MemI.smod, MemI.initial_st, MemI.v_mem,
        Iris.Std.lookup_singleton] at Hmem
      subst ov
      iunfold state_cell_tgt in MEM
      iunfold IstFull, Ist
      iexists (Mem.load_mem.{g+1} genv)
      iexists (fun blk ofs =>
        match mem_init_val genv blk ofs with
        | some gv => some (DFracAgree.mk (DFrac.own (1 : Qp)) (Vint gv.down))
        | none => none)
      isplitl [MEM]
      · iexact MEM
      isplitl []
      · ipure_intro
        exact ⟨sim_mem_load_mem (genv := genv),
          mem_wf_load_mem (genv := genv)⟩
      · iunfold MemA.init_cond in INIT
        imodintro
        ieval (change _ ⊢ mem_init_auth («Σ» := «Σ») genv)
        iexact INIT
  · iunfold ISim.sim_funs
    iintro %Hwf
    isplitl []
    · ipure_intro
      constructor
      · intro k v Hlookup
        simp [SRC, MemA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
          MemA.smod, MemA.fnsems, cStart_lookup_extTreeMap_map] at Hlookup
        rcases Hlookup with ⟨a, hget, hv⟩
        subst v
        cases a with
        | none =>
            rw [Iris.Std.LawfulPartialMap.ofList_cons,
              Iris.Std.lookup_insert_Some] at hget
            rcases hget with ⟨_, hget⟩ | ⟨_, hget⟩
            · cases hget
            rw [Iris.Std.LawfulPartialMap.ofList_cons,
              Iris.Std.lookup_insert_Some] at hget
            rcases hget with ⟨_, hget⟩ | ⟨_, hget⟩
            · cases hget
            rw [Iris.Std.LawfulPartialMap.ofList_cons,
              Iris.Std.lookup_insert_Some] at hget
            rcases hget with ⟨_, hget⟩ | ⟨_, hget⟩
            · cases hget
            rw [Iris.Std.LawfulPartialMap.ofList_cons,
              Iris.Std.lookup_insert_Some] at hget
            rcases hget with ⟨_, hget⟩ | ⟨_, hget⟩
            · cases hget
            rw [Iris.Std.LawfulPartialMap.ofList_cons,
              Iris.Std.lookup_insert_Some] at hget
            rcases hget with ⟨_, hget⟩ | ⟨_, hget⟩
            · cases hget
            rw [Iris.Std.LawfulPartialMap.ofList_cons,
              Iris.Std.lookup_insert_Some] at hget
            rcases hget with ⟨_, hget⟩ | ⟨_, hget⟩
            · cases hget
            change PartialMap.get? (∅ : fnsemmap.{g+1} «Σ») k =
              some none at hget
            rw [Iris.Std.lookup_empty] at hget
            cases hget
        | some _ =>
            simp
      · intro fn Hfn
        rw [Iris.Std.elem_of_dom] at Hfn ⊢
        simp [SRC, MemA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
          MemA.smod, MemA.fnsems, cStart_lookup_extTreeMap_map] at Hfn
        by_cases halloc : fname.funid (fn_name MemHdr.alloc.{g+1}) = fn
        · rw [← halloc]
          simp [TGT, MemI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
            MemI.smod, MemI.fnsems, cStart_lookup_extTreeMap_map]
          rw [Iris.Std.LawfulPartialMap.ofList_cons,
            Iris.Std.lookup_insert]
          rfl
        · rw [Iris.Std.LawfulPartialMap.ofList_cons,
            Iris.Std.lookup_insert_ne halloc] at Hfn
          by_cases hfree : fname.funid (fn_name MemHdr.free.{g+1}) = fn
          · rw [← hfree]
            simp [TGT, MemI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
              MemI.smod, MemI.fnsems, cStart_lookup_extTreeMap_map]
            rw [Iris.Std.LawfulPartialMap.ofList_cons,
              Iris.Std.lookup_insert_ne (by decide)]
            rw [Iris.Std.LawfulPartialMap.ofList_cons,
              Iris.Std.lookup_insert]
            rfl
          · rw [Iris.Std.LawfulPartialMap.ofList_cons,
              Iris.Std.lookup_insert_ne hfree] at Hfn
            by_cases hload : fname.funid (fn_name MemHdr.load.{g+1}) = fn
            · rw [← hload]
              simp [TGT, MemI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
                MemI.smod, MemI.fnsems, cStart_lookup_extTreeMap_map]
              rw [Iris.Std.LawfulPartialMap.ofList_cons,
                Iris.Std.lookup_insert_ne (by decide)]
              rw [Iris.Std.LawfulPartialMap.ofList_cons,
                Iris.Std.lookup_insert_ne (by decide)]
              rw [Iris.Std.LawfulPartialMap.ofList_cons,
                Iris.Std.lookup_insert]
              rfl
            · rw [Iris.Std.LawfulPartialMap.ofList_cons,
                Iris.Std.lookup_insert_ne hload] at Hfn
              by_cases hstore : fname.funid (fn_name MemHdr.store.{g+1}) = fn
              · rw [← hstore]
                simp [TGT, MemI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
                  MemI.smod, MemI.fnsems, cStart_lookup_extTreeMap_map]
                rw [Iris.Std.LawfulPartialMap.ofList_cons,
                  Iris.Std.lookup_insert_ne (by decide)]
                rw [Iris.Std.LawfulPartialMap.ofList_cons,
                  Iris.Std.lookup_insert_ne (by decide)]
                rw [Iris.Std.LawfulPartialMap.ofList_cons,
                  Iris.Std.lookup_insert_ne (by decide)]
                rw [Iris.Std.LawfulPartialMap.ofList_cons,
                  Iris.Std.lookup_insert]
                rfl
              · rw [Iris.Std.LawfulPartialMap.ofList_cons,
                  Iris.Std.lookup_insert_ne hstore] at Hfn
                by_cases hcmp : fname.funid (fn_name MemHdr.cmp.{g+1}) = fn
                · rw [← hcmp]
                  simp [TGT, MemI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
                    MemI.smod, MemI.fnsems, cStart_lookup_extTreeMap_map]
                  rw [Iris.Std.LawfulPartialMap.ofList_cons,
                    Iris.Std.lookup_insert_ne (by decide)]
                  rw [Iris.Std.LawfulPartialMap.ofList_cons,
                    Iris.Std.lookup_insert_ne (by decide)]
                  rw [Iris.Std.LawfulPartialMap.ofList_cons,
                    Iris.Std.lookup_insert_ne (by decide)]
                  rw [Iris.Std.LawfulPartialMap.ofList_cons,
                    Iris.Std.lookup_insert_ne (by decide)]
                  rw [Iris.Std.LawfulPartialMap.ofList_cons,
                    Iris.Std.lookup_insert]
                  rfl
                · rw [Iris.Std.LawfulPartialMap.ofList_cons,
                    Iris.Std.lookup_insert_ne hcmp] at Hfn
                  by_cases hcas : fname.funid (fn_name MemHdr.cas.{g+1}) = fn
                  · rw [← hcas]
                    simp [TGT, MemI.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
                      MemI.smod, MemI.fnsems, cStart_lookup_extTreeMap_map]
                    rw [Iris.Std.LawfulPartialMap.ofList_cons,
                      Iris.Std.lookup_insert_ne (by decide)]
                    rw [Iris.Std.LawfulPartialMap.ofList_cons,
                      Iris.Std.lookup_insert_ne (by decide)]
                    rw [Iris.Std.LawfulPartialMap.ofList_cons,
                      Iris.Std.lookup_insert_ne (by decide)]
                    rw [Iris.Std.LawfulPartialMap.ofList_cons,
                      Iris.Std.lookup_insert_ne (by decide)]
                    rw [Iris.Std.LawfulPartialMap.ofList_cons,
                      Iris.Std.lookup_insert_ne (by decide)]
                    rw [Iris.Std.LawfulPartialMap.ofList_cons,
                      Iris.Std.lookup_insert]
                    rfl
                  · rw [Iris.Std.LawfulPartialMap.ofList_cons,
                      Iris.Std.lookup_insert_ne hcas] at Hfn
                    change (PartialMap.get? (∅ : fnsemmap.{g+1} «Σ»)
                      fn).isSome = true at Hfn
                    rw [Iris.Std.lookup_empty] at Hfn
                    cases Hfn
    · iintro %fn %Hfn
      rw [Iris.Std.elem_of_dom] at Hfn
      simp [SRC, MemA.t, SMod.to_mod, Mod.fnsems, SMod.fnsems,
        MemA.smod, MemA.fnsems, cStart_lookup_extTreeMap_map] at Hfn
      by_cases halloc : fname.funid (fn_name MemHdr.alloc.{g+1}) = fn
      · rw [← halloc]
        exact simF_alloc (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
          (genv := genv) (sp := sp)
      · by_cases hfree : fname.funid (fn_name MemHdr.free.{g+1}) = fn
        · rw [← hfree]
          exact simF_free (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
            (genv := genv) (sp := sp)
        · by_cases hload : fname.funid (fn_name MemHdr.load.{g+1}) = fn
          · rw [← hload]
            exact simF_load (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ)
              (genv := genv) (sp := sp)
          · by_cases hstore : fname.funid (fn_name MemHdr.store.{g+1}) = fn
            · rw [← hstore]
              exact simF_store (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                (τ := τ) (genv := genv) (sp := sp)
            · by_cases hcmp : fname.funid (fn_name MemHdr.cmp.{g+1}) = fn
              · rw [← hcmp]
                exact simF_cmp (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                  (τ := τ) (genv := genv) (sp := sp)
              · by_cases hcas : fname.funid (fn_name MemHdr.cas.{g+1}) = fn
                · rw [← hcas]
                  exact simF_cas (Γ := Γ) («Σ» := «Σ») (α := α) (β := β)
                    (τ := τ) (genv := genv) (sp := sp)
                · rw [Iris.Std.LawfulPartialMap.ofList_cons,
                    Iris.Std.lookup_insert_ne halloc] at Hfn
                  rw [Iris.Std.LawfulPartialMap.ofList_cons,
                    Iris.Std.lookup_insert_ne hfree] at Hfn
                  rw [Iris.Std.LawfulPartialMap.ofList_cons,
                    Iris.Std.lookup_insert_ne hload] at Hfn
                  rw [Iris.Std.LawfulPartialMap.ofList_cons,
                    Iris.Std.lookup_insert_ne hstore] at Hfn
                  rw [Iris.Std.LawfulPartialMap.ofList_cons,
                    Iris.Std.lookup_insert_ne hcmp] at Hfn
                  rw [Iris.Std.LawfulPartialMap.ofList_cons,
                    Iris.Std.lookup_insert_ne hcas] at Hfn
                  change (PartialMap.get? (∅ : fnsemmap.{g+1} «Σ»)
                    fn).isSome = true at Hfn
                  rw [Iris.Std.lookup_empty] at Hfn
                  cases Hfn

@[rocq_alias MemIA.ctxr]
theorem ctxr :
    CRIS.MemA.init_cond («Σ» := «Σ») genv ⊢@{iProp «Σ»}
      ctx_refines (Γ := Γ) (α := α) (β := β)
        (TGT (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) genv)
        (SRC (Γ := Γ) (α := α) (β := β) (τ := τ) sp) := by
  iintro INIT
  iapply (main_adequacy (τ := τ)
    (TGT (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) (τ := τ) genv)
    (SRC (Γ := Γ) (α := α) (β := β) (τ := τ) sp))
  iapply (sim (genv := genv) (sp := sp))
  iexact INIT

end MemIA

end

end CRIS
