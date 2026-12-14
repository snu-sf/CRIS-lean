/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import ClightPlus.Mem.IA.Start

public import ClightPlus.Mem.ClightPlusMemI
public import ClightPlus.Mem.IA.ClightPlusMemIAproofHeader
public import ClightPlus.Mem.ClightPlusMemRAUpdate
public import CRIS.Simulations.MSim.SimNotations
public import CRIS.Simulations.MSim.TacticsInit
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Concrete-to-abstract memory-capture proof

Lean port of `mem/ClightPlusMemIAproof_capture.v`.
-/

namespace ClightPlus

open CRIS itreeS
open Iris BI Iris.Discrete Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.iris.style.nameCheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 20000000

noncomputable section

namespace ClightPlusMemIAproof_capture

/-- Eliminate a memory simulation at fixed full-authority resources.

Generalizing the resource index first avoids dependent elimination through
Agree's quotient. Only its proved injectivity is used to recover p and a.
This source candidate has not been elaborated under Lean 4.36. -/
private theorem sim_mem_fixed_parts
    (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA)
    (mem_tgt : Mem.mem)
    (SIM : sim_mem
      (((Iris.Discrete.Auth.authFull p,
          Iris.Discrete.Auth.authFull a), s), c) mem_tgt) :
    (∀ b ofs, 0 ≤ ofs →
      sim_cnt (p b ofs)
        (PMap.get b mem_tgt.mem_access ofs)
        (ZMap.get ofs (PMap.get b mem_tgt.mem_contents))) ∧
    (∀ ob,
      match ob with
      | some b => sim_concrete (c (some b))
          (PTree.get b mem_tgt.mem_concrete)
      | none => c none = some (Shot Ptrofs.zero)) ∧
    (∀ ob,
      match ob with
      | some b =>
          sim_allocated (a b) (s (some b))
              (PMap.get b mem_tgt.mem_access)
              (PMap.get b mem_tgt.mem_contents) ∧
            (Ple mem_tgt.nextblock b → s (some b) = some Pending) ∧
            s (some b) ≠ Iris.Discrete.CMRA.unit
      | none => s none = some (Shot 0)) ∧
    (∀ b ofs q mv sz,
      0 ≤ ofs ∧ ofs < sz → p b ofs = some (q, mv) →
      s (some b) = some (Shot sz) →
      ∃ q2 tg, a b = some (q2, tg)) := by
  generalize INDEX :
    ((((Iris.Discrete.Auth.authFull p,
          Iris.Discrete.Auth.authFull a), s), c) : memUR) = res at SIM
  cases SIM with
  | sim_mem_intro target p' a' s' c' SIM_CNT SIM_CONC SIM_ALLOC SIM_CA =>
      have Hpa := congrArg (fun r : memUR => Iris.Discrete.View.auth r.1.1.1) INDEX
      have Haa := congrArg (fun r : memUR => Iris.Discrete.View.auth r.1.1.2) INDEX
      have Hp : p = p' := Iris.Discrete.Agree.toAgree_inj
        (congrArg Prod.snd (Option.some.inj Hpa))
      have Ha : a = a' := Iris.Discrete.Agree.toAgree_inj
        (congrArg Prod.snd (Option.some.inj Haa))
      have Hs : s = s' := congrArg (fun r : memUR => r.1.2) INDEX
      have Hc : c = c' := congrArg (fun r : memUR => r.2) INDEX
      subst p'
      subst a'
      subst s'
      subst c'
      exact ⟨SIM_CNT, SIM_CONC, SIM_ALLOC, SIM_CA⟩

theorem sim_concrete_cases
    {cres : Option (oneshotR ptrofsO)}
    {conc : Option _root_.Int} (H : sim_concrete cres conc) :
    (∃ base, cres = some (Shot base) ∧
      conc = some (Ptrofs.unsigned base)) ∨
    (cres = some Pending ∧ conc = none) := by
  cases H with
  | sim_captured base RES =>
      exact Or.inl ⟨base, RES, rfl⟩
  | sim_logical RES =>
      exact Or.inr ⟨RES, rfl⟩

theorem sim_allocated_perm_in_range
    (a : __allocatedRA) (s : _blocksizeRA)
    (mem_tgt : Mem.mem) (blk : block) (sz ofs : _root_.Int)
    (PERM : a blk ≠ Iris.Discrete.CMRA.unit)
    (SZ : s (some blk) = some (Shot sz))
    (RANGE : 0 ≤ ofs ∧ ofs < sz)
    (SIM_ALLOC : sim_allocated (a blk) (s (some blk))
      (PMap.get blk mem_tgt.mem_access)
      (PMap.get blk mem_tgt.mem_contents)) :
    Mem.perm mem_tgt blk ofs Cur Nonempty := by
  cases SIM_ALLOC with
  | sim_allocated_empty RES =>
      exact (PERM RES).elim
  | sim_allocated_nonempty q tag size init minp RES SRES
      DYNAMIC COMMON Qwf Qnonempty Qfree PERMinrange PERMoutrange =>
      have Hshot := Option.some.inj (SRES.symm.trans SZ)
      have Hsize : size = sz :=
        Iris.Discrete.Agree.toAgree_inj (Csum.inr.inj Hshot)
      subst size
      have Hinit : init ≤ 0 := by
        cases tag with
        | Dynamic =>
            have H := (DYNAMIC rfl).2
            rw [H]
            simp [Mptr, Archi.ptr64, size_chunk]
        | Local =>
            have H := COMMON (by simp)
            omega
        | Unfreeable =>
            have H := COMMON (by simp)
            omega
      obtain ⟨p, HPERM, Horder⟩ :=
        PERMinrange ofs ⟨by omega, RANGE.2⟩
      unfold Mem.perm Mem.perm_order'
      rw [HPERM]
      exact perm_order_trans p minp Nonempty Horder (perm_any_N minp)

theorem sim_allocated_perm_zero
    (a : __allocatedRA) (s : _blocksizeRA)
    (mem_tgt : Mem.mem) (blk : block) (sz : _root_.Int)
    (PERM : a blk ≠ Iris.Discrete.CMRA.unit)
    (SZ : s (some blk) = some (Shot sz) ∧ 0 < sz)
    (SIM_ALLOC : sim_allocated (a blk) (s (some blk))
      (PMap.get blk mem_tgt.mem_access)
      (PMap.get blk mem_tgt.mem_contents)) :
    Mem.perm mem_tgt blk 0 Cur Nonempty := by
  exact sim_allocated_perm_in_range a s mem_tgt blk sz 0 PERM SZ.1
    ⟨by omega, SZ.2⟩ SIM_ALLOC

theorem sim_concrete_shot
    {cres : Option (oneshotR ptrofsO)}
    {conc : Option _root_.Int} (addr : ptrofs)
    (SIM_CONC : sim_concrete cres conc)
    (SHOT : cres = some (Shot addr)) :
    conc = some (Ptrofs.unsigned addr) := by
  rcases sim_concrete_cases SIM_CONC with
      ⟨base, Hbase, Hconc⟩ | ⟨Hpending, Hconc⟩
  · have Hshot := Option.some.inj (Hbase.symm.trans SHOT)
    have Heq : base = addr :=
      Iris.Discrete.Agree.toAgree_inj (Csum.inr.inj Hshot)
    simpa only [Heq] using Hconc
  · have Hbad := Hpending.symm.trans SHOT
    simp [Pending, Shot] at Hbad

theorem perm_max_lookup
    (mem_tgt : Mem.mem) (blk : block) (ofs : _root_.Int)
    (PERM : Mem.perm mem_tgt blk ofs Max Nonempty) :
    ∃ p, PMap.get blk mem_tgt.mem_access ofs Max = some p := by
  unfold Mem.perm Mem.perm_order' at PERM
  cases Hget : PMap.get blk mem_tgt.mem_access ofs Max with
  | none => simp [Hget] at PERM
  | some pm => exact Exists.intro pm rfl

theorem sim_mem_allocated_separated
    (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA)
    (mem_tgt : Mem.mem)
    (SIM : sim_mem (((● p, ● a), s), c) mem_tgt)
    (b0 b1 : block) (sz0 sz1 : _root_.Int)
    (addr0 addr1 : ptrofs)
    (SZPOS0 : 0 < sz0) (SZPOS1 : 0 < sz1)
    (DIF : b0 ≠ b1)
    (PERM0 : a b0 ≠ Iris.Discrete.CMRA.unit)
    (PERM1 : a b1 ≠ Iris.Discrete.CMRA.unit)
    (SZ0 : s (some b0) = some (Shot sz0))
    (SZ1 : s (some b1) = some (Shot sz1))
    (CONC0 : c (some b0) = some (Shot addr0))
    (CONC1 : c (some b1) = some (Shot addr1)) :
    sz0 ≤ Ptrofs.unsigned addr1 - Ptrofs.unsigned addr0 ∨
      sz1 ≤ Ptrofs.unsigned addr0 - Ptrofs.unsigned addr1 := by
  rcases sim_mem_fixed_parts p a s c mem_tgt SIM with
      ⟨SIM_CNT, SIM_CONC, SIM_ALLOC, SIM_CA⟩
  have Hphys0 := sim_concrete_shot addr0
    (SIM_CONC (some b0)) CONC0
  have Hphys1 := sim_concrete_shot addr1
    (SIM_CONC (some b1)) CONC1
  by_contra Hsep
  have Hlt0 :
      Ptrofs.unsigned addr1 - Ptrofs.unsigned addr0 < sz0 := by
    by_contra H
    apply Hsep
    exact Or.inl (by omega)
  have Hlt1 :
      Ptrofs.unsigned addr0 - Ptrofs.unsigned addr1 < sz1 := by
    by_contra H
    apply Hsep
    exact Or.inr (by omega)
  by_cases Hle : Ptrofs.unsigned addr0 ≤ Ptrofs.unsigned addr1
  · have HRANGE0 : 0 ≤ Ptrofs.unsigned addr1 -
        Ptrofs.unsigned addr0 ∧
        Ptrofs.unsigned addr1 - Ptrofs.unsigned addr0 < sz0 :=
      ⟨by omega, Hlt0⟩
    have HPERM0 := sim_allocated_perm_in_range a s mem_tgt b0 sz0
      (Ptrofs.unsigned addr1 - Ptrofs.unsigned addr0)
      PERM0 SZ0 HRANGE0 (SIM_ALLOC (some b0)).1
    have HPERM1 := sim_allocated_perm_in_range a s mem_tgt b1 sz1 0
      PERM1 SZ1 ⟨by omega, SZPOS1⟩ (SIM_ALLOC (some b1)).1
    obtain ⟨maxp0, Hmaxp0⟩ := perm_max_lookup mem_tgt b0
      (Ptrofs.unsigned addr1 - Ptrofs.unsigned addr0)
      (Mem.perm_cur_max mem_tgt b0
        (Ptrofs.unsigned addr1 - Ptrofs.unsigned addr0)
        Nonempty HPERM0)
    obtain ⟨maxp1, Hmaxp1⟩ := perm_max_lookup mem_tgt b1 0
      (Mem.perm_cur_max mem_tgt b1 0 Nonempty HPERM1)
    have HA0 : Mem.addr_in_block mem_tgt.mem_concrete
        mem_tgt.mem_access (Ptrofs.unsigned addr1) b0 := by
      refine Mem.addr_in_block.addr_in_block_intro
        (Ptrofs.unsigned addr0) Hphys0 ⟨maxp0, ?_⟩ ?_
      · simpa only using Hmaxp0
      · have H0 := Ptrofs.unsigned_range addr0
        have H1 := Ptrofs.unsigned_range addr1
        constructor <;> omega
    have HA1 : Mem.addr_in_block mem_tgt.mem_concrete
        mem_tgt.mem_access (Ptrofs.unsigned addr1) b1 := by
      refine Mem.addr_in_block.addr_in_block_intro
        (Ptrofs.unsigned addr1) Hphys1 ⟨maxp1, ?_⟩ ?_
      · simpa only [sub_self] using Hmaxp1
      · have H1 := Ptrofs.unsigned_range addr1
        constructor <;> omega
    exact DIF (mem_tgt.no_concrete_overlap
      (Ptrofs.unsigned addr1) b0 b1 HA0 HA1)
  · have Hle' : Ptrofs.unsigned addr1 < Ptrofs.unsigned addr0 := by
      omega
    have HRANGE1 : 0 ≤ Ptrofs.unsigned addr0 -
        Ptrofs.unsigned addr1 ∧
        Ptrofs.unsigned addr0 - Ptrofs.unsigned addr1 < sz1 :=
      ⟨by omega, Hlt1⟩
    have HPERM0 := sim_allocated_perm_in_range a s mem_tgt b0 sz0 0
      PERM0 SZ0 ⟨by omega, SZPOS0⟩ (SIM_ALLOC (some b0)).1
    have HPERM1 := sim_allocated_perm_in_range a s mem_tgt b1 sz1
      (Ptrofs.unsigned addr0 - Ptrofs.unsigned addr1)
      PERM1 SZ1 HRANGE1 (SIM_ALLOC (some b1)).1
    obtain ⟨maxp0, Hmaxp0⟩ := perm_max_lookup mem_tgt b0 0
      (Mem.perm_cur_max mem_tgt b0 0 Nonempty HPERM0)
    obtain ⟨maxp1, Hmaxp1⟩ := perm_max_lookup mem_tgt b1
      (Ptrofs.unsigned addr0 - Ptrofs.unsigned addr1)
      (Mem.perm_cur_max mem_tgt b1
        (Ptrofs.unsigned addr0 - Ptrofs.unsigned addr1)
        Nonempty HPERM1)
    have HA0 : Mem.addr_in_block mem_tgt.mem_concrete
        mem_tgt.mem_access (Ptrofs.unsigned addr0) b0 := by
      refine Mem.addr_in_block.addr_in_block_intro
        (Ptrofs.unsigned addr0) Hphys0 ⟨maxp0, ?_⟩ ?_
      · simpa only [sub_self] using Hmaxp0
      · have H0 := Ptrofs.unsigned_range addr0
        constructor <;> omega
    have HA1 : Mem.addr_in_block mem_tgt.mem_concrete
        mem_tgt.mem_access (Ptrofs.unsigned addr0) b1 := by
      refine Mem.addr_in_block.addr_in_block_intro
        (Ptrofs.unsigned addr1) Hphys1 ⟨maxp1, ?_⟩ ?_
      · simpa only using Hmaxp1
      · have H0 := Ptrofs.unsigned_range addr0
        have H1 := Ptrofs.unsigned_range addr1
        constructor <;> omega
    exact DIF (mem_tgt.no_concrete_overlap
      (Ptrofs.unsigned addr0) b0 b1 HA0 HA1)

theorem sim_mem_point_allocated
    (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA)
    (mem_tgt : Mem.mem)
    (SIM : sim_mem (((● p, ● a), s), c) mem_tgt)
    (b : block) (ofs sz : _root_.Int)
    (q : Iris.Discrete.DFrac Iris.Std.Qp) (mv : Iris.Discrete.Agree memvalO)
    (RANGE : 0 ≤ ofs ∧ ofs < sz)
    (POINT : p b ofs = some (q, mv))
    (SIZE : s (some b) = some (Shot sz)) :
    ∃ q2 tg, a b = some (q2, tg) := by
  rcases sim_mem_fixed_parts p a s c mem_tgt SIM with
      ⟨SIM_CNT, SIM_CONC, SIM_ALLOC, SIM_CA⟩
  exact SIM_CA b ofs q mv sz RANGE POINT SIZE

theorem sim_mem_size_nonunit
    (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA)
    (mem_tgt : Mem.mem)
    (SIM : sim_mem (((● p, ● a), s), c) mem_tgt)
    (k : Option block) : s k ≠ Iris.Discrete.CMRA.unit := by
  rcases sim_mem_fixed_parts p a s c mem_tgt SIM with
      ⟨SIM_CNT, SIM_CONC, SIM_ALLOC, SIM_CA⟩
  cases k with
  | none =>
      rw [SIM_ALLOC none]
      simp [Shot]
  | some b => exact (SIM_ALLOC (some b)).2.2

theorem sim_mem_address_nonunit
    (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA)
    (mem_tgt : Mem.mem)
    (SIM : sim_mem (((● p, ● a), s), c) mem_tgt)
    (k : Option block) : c k ≠ Iris.Discrete.CMRA.unit := by
  rcases sim_mem_fixed_parts p a s c mem_tgt SIM with
      ⟨SIM_CNT, SIM_CONC, SIM_ALLOC, SIM_CA⟩
  cases k with
  | none =>
      rw [SIM_CONC none]
      simp [Shot]
  | some b =>
      rcases sim_concrete_cases (SIM_CONC (some b)) with
          ⟨base, Hshot, Hconc⟩ | ⟨Hpending, Hconc⟩
      · rw [Hshot]
        simp [Shot]
      · rw [Hpending]
        simp [Pending]

@[rocq_alias ClightPlusMemIAproof_capture.capture_match]
theorem capture_match
    (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA)
    (mem_tgt mem_tgt' : Mem.mem) (blk : block)
    (addr sz : _root_.Int)
    (PERM : a blk ≠ Iris.Discrete.CMRA.unit)
    (SZ : s (some blk) = some (Shot sz) ∧ 0 < sz)
    (SIM : sim_mem (((● p, ● a), s), c) mem_tgt)
    (TGTCAP : Mem.capture mem_tgt blk addr mem_tgt') :
    sim_mem
      ((((● p, ● a), s),
        update c (some blk) (some (Shot (Ptrofs.repr addr)))) : memUR)
      mem_tgt' := by
  rcases sim_mem_fixed_parts p a s c mem_tgt SIM with
      ⟨SIM_CNT, SIM_CONC, SIM_ALLOC, SIM_CA⟩
  cases TGTCAP with
  | capture_intro VALID CONTENTS ACCESS NEXTBLOCK CAPTURED PREVADDR =>
      apply sim_mem.sim_mem_intro
      · intro b ofs Hnonneg
        simpa only [← ACCESS, ← CONTENTS] using
          SIM_CNT b ofs Hnonneg
      · intro ob
        cases ob with
        | none =>
            rw [update_diff_blk c (some blk) none
              (some (Shot (Ptrofs.repr addr))) (by simp)]
            exact SIM_CONC none
        | some b =>
            change sim_concrete
              (update c (some blk) (some (Shot (Ptrofs.repr addr)))
                (some b))
              (PTree.get b mem_tgt'.mem_concrete)
            by_cases Hb : b = blk
            · subst b
              rw [update_same_blk]
              rcases sim_concrete_cases (SIM_CONC (some blk)) with
                  ⟨base, Hbase, Hconc⟩ | ⟨Hpending, Hnone⟩
              · obtain ⟨Haddr, Htrees⟩ :=
                  PREVADDR (Ptrofs.unsigned base) Hconc
                have Hrepr : Ptrofs.repr addr = base := by
                  rw [← Haddr, Ptrofs.repr_unsigned]
                rw [Hrepr, ← Htrees, Hconc]
                exact sim_concrete.sim_captured _ base rfl
              · have Htrees := CAPTURED Hnone
                have HpermOld :
                    Mem.perm mem_tgt blk 0 Cur Nonempty :=
                  sim_allocated_perm_zero a s mem_tgt blk sz PERM SZ
                    (SIM_ALLOC (some blk)).1
                have HpermNew :
                    Mem.perm mem_tgt' blk 0 Cur Nonempty := by
                  unfold Mem.perm Mem.perm_order' at HpermOld ⊢
                  simpa only [← ACCESS] using HpermOld
                have Hweak : Mem._weak_valid_pointer
                    mem_tgt'.mem_access blk 0 Max :=
                  Or.inl (Mem.perm_cur_max mem_tgt' blk 0 Nonempty HpermNew)
                have Hrange := mem_tgt'.weak_valid_address_range
                  blk addr 0 (by rw [Htrees, PTree.gss])
                  (by omega) (by exact wordModulus_pos Ptrofs.wordsize) Hweak
                have Hbounds : 0 ≤ addr ∧ addr ≤ Ptrofs.max_unsigned := by
                  cases Hrange with
                  | in_range_intro Hlo Hhi =>
                      constructor
                      · omega
                      · change addr ≤ Ptrofs.modulus - 1
                        omega
                rw [Htrees, PTree.gss]
                simpa only [Ptrofs.unsigned_repr addr Hbounds] using
                  (sim_concrete.sim_captured
                    (some (Shot (Ptrofs.repr addr)))
                    (Ptrofs.repr addr) rfl)
            · rw [update_diff_blk c (some blk) (some b)
                (some (Shot (Ptrofs.repr addr))) (by
                  intro H
                  exact Hb (Option.some.inj H).symm)]
              rw [← Mem.concrete_other
                (Mem.capture.capture_intro VALID CONTENTS ACCESS NEXTBLOCK
                  CAPTURED PREVADDR) b Hb]
              exact SIM_CONC (some b)
      · intro ob
        cases ob with
        | none => exact SIM_ALLOC none
        | some b =>
            simpa only [← ACCESS, ← CONTENTS, ← NEXTBLOCK] using
              SIM_ALLOC (some b)
      · exact SIM_CA

@[rocq_alias ClightPlusMemIAproof_capture.update_same_blk_block_address]
theorem update_same_blk_block_address {K : Type _} [Dec K]
    (m : K → _blockaddressRA) (k : K)
    (v : _blockaddressRA) :
    update m k v k = v := by
  exact update_same_blk m k v

@[rocq_alias ClightPlusMemIAproof_capture.update_diff_blk_block_address]
theorem update_diff_blk_block_address {K : Type _} [Dec K]
    (m : K → _blockaddressRA) (k k' : K)
    (v : _blockaddressRA) (NEQ : k ≠ k') :
    update m k v k' = m k' := by
  exact update_diff_blk m k k' v NEQ

@[rocq_alias ClightPlusMemIAproof_capture.capture_progress]
theorem capture_progress
    (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA)
    (mem_tgt mem_tgt' : Mem.mem) (blk : block)
    (addr : _root_.Int) (tg : tag) (qa : Iris.Std.Qp) (sz : _root_.Int)
    (PERM : a blk ≠ Iris.Discrete.CMRA.unit)
    (SZ : s (some blk) = some (Shot sz) ∧ 0 < sz)
    (SIM : sim_mem (((● p, ● a), s), c) mem_tgt)
    (TGTCAP : Mem.capture mem_tgt blk addr mem_tgt') :
    Iris.Discrete.Update (α := memUR)
      ((((Iris.Discrete.Auth.authFull p,
          (Iris.Discrete.Auth.authFull a : _allocatedRA) •
            Iris.Discrete.Auth.frag
              (__allocated_with blk tg qa)),
        s), c) : memUR)
      (Iris.Discrete.CMRA.op (α := memUR)
        ((((Iris.Discrete.Auth.authFull p,
              Iris.Discrete.Auth.authFull a),
            s), update c (some blk)
              (some (Shot (Ptrofs.repr addr)))) : memUR)
        (Iris.Discrete.CMRA.op (α := memUR)
          (_allocated_with blk tg qa : memUR)
          (_has_base (some blk) (Ptrofs.repr addr) : memUR))) := by
  have SIM' := capture_match p a s c mem_tgt mem_tgt' blk addr sz
    PERM SZ SIM TGTCAP
  rcases sim_mem_fixed_parts p a s c mem_tgt SIM with
      ⟨SIM_CNT, SIM_CONC, SIM_ALLOC, SIM_CA⟩
  have SIM0 : sim_mem (((● p, ● a), s), c) mem_tgt :=
    sim_mem.sim_mem_intro mem_tgt p a s c
      SIM_CNT SIM_CONC SIM_ALLOC SIM_CA
  rcases sim_concrete_cases (SIM_CONC (some blk)) with
      ⟨base, Hbase, Hconc⟩ | ⟨Hpending, Hnone⟩
  · cases TGTCAP with
    | capture_intro VALID CONTENTS ACCESS NEXTBLOCK CAPTURED PREVADDR =>
        obtain ⟨Haddr, Htrees⟩ :=
          PREVADDR (Ptrofs.unsigned base) Hconc
        have Hrepr : Ptrofs.repr addr = base := by
          rw [← Haddr, Ptrofs.repr_unsigned]
        have Hshot :
            c (some blk) = some (Shot (Ptrofs.repr addr)) := by
          simpa only [Hrepr] using Hbase
        have Hupdate :
            update c (some blk) (some (Shot (Ptrofs.repr addr))) = c := by
          funext k
          by_cases Hk : k = some blk
          · subst k
            rw [update_same_blk, Hshot]
          · rw [update_diff_blk c (some blk) k
              (some (Shot (Ptrofs.repr addr))) (Ne.symm Hk)]
        have Hsplit := mem_split_capture
          p a s c blk tg qa (Ptrofs.repr addr)
        rw [Hupdate] at Hsplit
        intro mz Hv
        unfold Iris.Discrete.CMRA.op
        rw [Iris.Discrete.CMRA.assoc, Hupdate]
        have Hval := congrArg (fun x : memUR => ✓ (x •? mz)) Hsplit
        exact Eq.mp Hval Hv
  · let c' : _blockaddressRA :=
      update c (some blk) (some (Shot (Ptrofs.repr addr)))
    have Gp : ∀ (b' : block) (q0 q1 : Iris.Discrete.DFrac Iris.Std.Qp)
        (mv0 mv1 : Iris.Discrete.Agree memvalO) (z z' sz' : _root_.Int)
        (addr' : ptrofs), blk ≠ b' →
        (0 ≤ z ∧ z < sz) → (0 ≤ z' ∧ z' < sz') →
        p blk z = some (q0, mv0) →
        p b' z' = some (q1, mv1) →
        s (some b') = some (Shot sz') →
        c (some b') = some (Shot addr') →
        sz' ≤ Ptrofs.unsigned (Ptrofs.repr addr) -
            Ptrofs.unsigned addr' ∨
          sz ≤ Ptrofs.unsigned addr' -
            Ptrofs.unsigned (Ptrofs.repr addr) := by
      intro b' q0 q1 mv0 mv1 z z' sz' addr' HDIF
        HRANGE0 HRANGE1 HPOINT0 HPOINT1 HSIZE1 HADDR1
      obtain ⟨qa0, tga0, HALLOC0⟩ := sim_mem_point_allocated
        p a s c' mem_tgt' SIM' blk z sz q0 mv0
        HRANGE0 HPOINT0 SZ.1
      obtain ⟨qa1, tga1, HALLOC1⟩ := sim_mem_point_allocated
        p a s c' mem_tgt' SIM' b' z' sz' q1 mv1
        HRANGE1 HPOINT1 HSIZE1
      have HNONUNIT0 : a blk ≠ Iris.Discrete.CMRA.unit := by
        intro HU
        rw [HU] at HALLOC0
        simp at HALLOC0
      have HNONUNIT1 : a b' ≠ Iris.Discrete.CMRA.unit := by
        intro HU
        rw [HU] at HALLOC1
        simp at HALLOC1
      have HADDR0 : c' (some blk) =
          some (Shot (Ptrofs.repr addr)) := by
        dsimp [c']
        rw [update_same_blk]
      have HADDR1' : c' (some b') = some (Shot addr') := by
        dsimp [c']
        rw [update_diff_blk c (some blk) (some b')
          (some (Shot (Ptrofs.repr addr))) (by
            intro H
            exact HDIF (Option.some.inj H))]
        exact HADDR1
      have Hsep := sim_mem_allocated_separated p a s c' mem_tgt' SIM'
        blk b' sz sz' (Ptrofs.repr addr) addr'
        (by omega) (by omega) HDIF HNONUNIT0 HNONUNIT1
        SZ.1 HSIZE1 HADDR0 HADDR1'
      exact Hsep.symm
    have Ga : ∀ (b' : block) (q' : Iris.Discrete.DFrac Iris.Std.Qp)
        (tg' : Iris.Discrete.Agree tagO) (sz' : _root_.Int) (addr' : ptrofs),
        0 < sz → 0 < sz' → b' ≠ blk →
        a b' = some (q', tg') →
        s (some b') = some (Shot sz') →
        c (some b') = some (Shot addr') →
        sz ≤ Ptrofs.unsigned addr' -
            Ptrofs.unsigned (Ptrofs.repr addr) ∨
          sz' ≤ Ptrofs.unsigned (Ptrofs.repr addr) -
            Ptrofs.unsigned addr' := by
      intro b' q' tg' sz' addr' HSZ0 HSZ1 HDIF
        HALLOC1 HSIZE1 HADDR1
      have HNONUNIT1 : a b' ≠ Iris.Discrete.CMRA.unit := by
        intro HU
        rw [HU] at HALLOC1
        simp at HALLOC1
      have HADDR0 : c' (some blk) =
          some (Shot (Ptrofs.repr addr)) := by
        dsimp [c']
        rw [update_same_blk]
      have HADDR1' : c' (some b') = some (Shot addr') := by
        dsimp [c']
        rw [update_diff_blk c (some blk) (some b')
          (some (Shot (Ptrofs.repr addr))) (by
            intro H
            exact HDIF (Option.some.inj H).symm)]
        exact HADDR1
      exact sim_mem_allocated_separated p a s c' mem_tgt' SIM'
        blk b' sz sz' (Ptrofs.repr addr) addr'
        HSZ0 HSZ1 (Ne.symm HDIF) PERM HNONUNIT1
        SZ.1 HSIZE1 HADDR0 HADDR1'
    have Gs : ∀ k, s k ≠ Iris.Discrete.CMRA.unit :=
      sim_mem_size_nonunit p a s c' mem_tgt' SIM'
    have Gc : ∀ k, c k ≠ Iris.Discrete.CMRA.unit :=
      sim_mem_address_nonunit p a s c mem_tgt SIM0
    simpa only [_allocated_with, _has_base] using
      (capture_update p a s c blk tg qa (Ptrofs.repr addr) sz
        SZ.1 Hpending Gp Ga Gs Gc)

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

variable (genv : GEnv.t.{0})

@[rocq_alias ClightPlusMemIAproof_capture.Ist]
def Ist (STATE : stateGS «Σ») : iProp «Σ» :=
  iprop(∃ mem_tgt : Mem.mem, ∃ mem_src : memUR,
    (MemI.v_mem ↦tgt (((mem_tgt : Mem.mem)↑) : Any.t.{0})) ∗
    ⌜sim_mem mem_src mem_tgt⌝ ∗
    own (clightmemGS.clightmem_name «Σ») (ULift.up mem_src : ClightMemRA) ∗
    ((uninit ((1 : Iris.Std.Qp) / 2) ∗
        genv_permissions_uncaptured genv genv Pos.P1 ∗
        (Vnullptr ≃[m_null] Vnullptr)) ∨ init))

variable (SpMem : specmap.{0} «Σ»)

@[rocq_alias ClightPlusMemIAproof_capture.genv_permissions_nil]
theorem genv_permissions_nil (genvenv g : GEnv.t.{0}) (b : block) :
    genv_permissions_uncaptured («Σ» := «Σ») genvenv g b ⊢
      genv_permissions [] genvenv g b := by
  induction g generalizing b with
  | nil =>
      simp [genv_permissions_uncaptured, genv_permissions]
  | cons hd g ih =>
      rcases hd with ⟨name, gd⟩
      simp only [genv_permissions_uncaptured, genv_permissions]
      cases Hcast : Any.downcast
          (T := globdef Clight.fundef Ctypes.type) gd with
      | none => simp
      | some defn =>
          cases defn with
          | Gfun f =>
              simp only [List.not_mem_nil, ↓reduceIte]
              iintro G
              icases G as (m) ⟨L, G⟩
              isplitl [L]
              · iexists m
                isplitl [L]
                · iexact L
                · iemp_intro
              · iapply (ih (Pos.succ b))
                iexact G
          | Gvar v =>
              simp only [List.not_mem_nil, ↓reduceIte]
              iintro G
              icases G with ⟨L, G⟩
              icases L as (m) ⟨L, C⟩
              isplitl [L C]
              · iexists m
                isplitl [L]
                · iexact L
                · isplitl []
                  · iemp_intro
                  · iexact C
              · iapply (ih (Pos.succ b))
                iexact G

theorem id2blk_none_cons
    (g : GEnv.t.{0}) (headName name : String) (gd : Any.t.{0})
    (N : (CEnv.load_genvenv ((headName, gd) :: g)).id2blk name = none) :
    name ≠ headName ∧ (CEnv.load_genvenv g).id2blk name = none := by
  unfold CEnv.load_genvenv at N ⊢
  simp only at N ⊢
  rw [find_idx_red] at N
  by_cases Hname : name = headName
  · simp [Hname] at N
  · constructor
    · exact Hname
    · cases Hfind : find_idx
          (fun p : String × Any.t.{0} => decide (name = p.1)) g with
      | none => simp
      | some result => simp [Hname, Hfind] at N

@[rocq_alias ClightPlusMemIAproof_capture.genv_permissions_none]
theorem genv_permissions_none
    (p : List String) (name : String)
    (gg g : GEnv.t.{0}) (b : block)
    (N : (CEnv.load_genvenv g).id2blk name = none) :
    genv_permissions («Σ» := «Σ») p gg g b ⊢
      genv_permissions (p ++ [name]) gg g b := by
  induction g generalizing b with
  | nil =>
      simp [genv_permissions]
  | cons hd g ih =>
      rcases hd with ⟨headName, gd⟩
      obtain ⟨Hne, Ntail⟩ := id2blk_none_cons g headName name gd N
      have Hhead : headName ≠ name := Ne.symm Hne
      simp only [genv_permissions]
      cases Hcast : Any.downcast
          (T := globdef Clight.fundef Ctypes.type) gd with
      | none => simp
      | some defn =>
          cases defn with
          | Gfun f =>
              simp only
              by_cases HP : headName ∈ p
              · have HP' : headName ∈ p ++ [name] := by
                  simp [HP]
                simp only [if_pos HP, if_pos HP']
                iintro G
                icases G with ⟨L, G⟩
                isplitl [L]
                · iexact L
                · iapply ih (Pos.succ b) Ntail
                  iexact G

              · have HP' : headName ∉ p ++ [name] := by
                  simp [HP, Hhead]
                simp only [if_neg HP, if_neg HP']
                iintro G
                icases G with ⟨L, G⟩
                isplitl [L]
                · iexact L
                · iapply ih (Pos.succ b) Ntail
                  iexact G
          | Gvar v =>
              simp only
              by_cases HP : headName ∈ p
              · have HP' : headName ∈ p ++ [name] := by
                  simp [HP]
                simp only [if_pos HP, if_pos HP']
                iintro G
                icases G with ⟨L, G⟩
                isplitl [L]
                · iexact L
                · iapply ih (Pos.succ b) Ntail
                  iexact G
              · have HP' : headName ∉ p ++ [name] := by
                  simp [HP, Hhead]
                simp only [if_neg HP, if_neg HP']
                iintro G
                icases G with ⟨L, G⟩
                isplitl [L]
                · iexact L
                · iapply ih (Pos.succ b) Ntail
                  iexact G

@[rocq_alias ClightPlusMemIAproof_capture.id2blk_cons]
theorem id2blk_cons (g : GEnv.t.{0}) (a : String) (n : Nat)
    (ID : (CEnv.load_genvenv g).id2blk a = some (Nat.succ n)) :
    ∃ (g' : GEnv.t.{0}) (h : String × Any.t.{0}),
      g = h :: g' ∧ (CEnv.load_genvenv g').id2blk a = some n := by
  cases g with
  | nil =>
      simp [CEnv.load_genvenv, find_idx, _find_idx] at ID
  | cons hd g =>
      rcases hd with ⟨headName, gd⟩
      refine ⟨g, (headName, gd), rfl, ?_⟩
      unfold CEnv.load_genvenv at ID ⊢
      simp only at ID ⊢
      rw [find_idx_red] at ID
      by_cases Hname : a = headName
      · simp [Hname] at ID
      · simp only [Hname, decide_false, Bool.false_eq_true,
          ↓reduceIte] at ID
        cases Hfind : find_idx
            (fun p : String × Any.t.{0} => decide (a = p.1)) g with
        | none => simp [Hfind] at ID
        | some result =>
            rcases result with ⟨idx, pair⟩
            simp [Hfind] at ID ⊢
            have Hidx : idx = n := by omega
            subst idx
            rfl

@[rocq_alias ClightPlusMemIAproof_capture.id2blk_in]
theorem id2blk_in (g : GEnv.t.{0}) (name : String) (n : Nat)
    (ID : (CEnv.load_genvenv g).id2blk name = some n) :
    name ∈ g.map Prod.fst := by
  induction g generalizing n with
  | nil =>
      simp [CEnv.load_genvenv, find_idx, _find_idx] at ID
  | cons hd g ih =>
      rcases hd with ⟨headName, gd⟩
      unfold CEnv.load_genvenv at ID
      simp only at ID
      rw [find_idx_red] at ID
      by_cases Hname : name = headName
      · simp [Hname]
      · simp only [Hname, decide_false, Bool.false_eq_true,
          ↓reduceIte] at ID
        cases Hfind : find_idx
            (fun p : String × Any.t.{0} => decide (name = p.1)) g with
        | none => simp [Hfind] at ID
        | some result =>
            rcases result with ⟨idx, pair⟩
            simp [Hfind] at ID
            have Htail : (CEnv.load_genvenv g).id2blk name = some idx := by
              unfold CEnv.load_genvenv
              simp [Hfind]
            simp only [List.map_cons, List.mem_cons]
            exact Or.inr (ih idx Htail)

@[rocq_alias ClightPlusMemIAproof_capture.genv_permissions_extend]
theorem genv_permissions_extend
    (q : List String) (name : String)
    (gg g : GEnv.t.{0}) (b : block)
    (NIN : name ∉ g.map Prod.fst) :
    genv_permissions («Σ» := «Σ») q gg g b ⊢
      genv_permissions (q ++ [name]) gg g b := by
  induction g generalizing b with
  | nil =>
      simp [genv_permissions]
  | cons hd g ih =>
      rcases hd with ⟨headName, gd⟩
      have Hne : headName ≠ name := by
        intro HEq
        apply NIN
        simp [HEq]
      have NINtail : name ∉ g.map Prod.fst := by
        intro Hmem
        apply NIN
        exact List.mem_cons_of_mem headName Hmem
      simp only [genv_permissions]
      cases Hcast : Any.downcast
          (T := globdef Clight.fundef Ctypes.type) gd with
      | none => simp
      | some defn =>
          cases defn with
          | Gfun f =>
              simp only
              by_cases HQ : headName ∈ q
              · have HQ' : headName ∈ q ++ [name] := by
                  simp [HQ]
                simp only [if_pos HQ, if_pos HQ']
                iintro G
                icases G with ⟨L, G⟩
                isplitl [L]
                · iexact L
                · iapply ih (Pos.succ b) NINtail
                  iexact G
              · have HQ' : headName ∉ q ++ [name] := by
                  simp [HQ, Hne]
                simp only [if_neg HQ, if_neg HQ']
                iintro G
                icases G with ⟨L, G⟩
                isplitl [L]
                · iexact L
                · iapply ih (Pos.succ b) NINtail
                  iexact G
          | Gvar v =>
              simp only
              by_cases HQ : headName ∈ q
              · have HQ' : headName ∈ q ++ [name] := by
                  simp [HQ]
                simp only [if_pos HQ, if_pos HQ']
                iintro G
                icases G with ⟨L, G⟩
                isplitl [L]
                · iexact L
                · iapply ih (Pos.succ b) NINtail
                  iexact G
              · have HQ' : headName ∉ q ++ [name] := by
                  simp [HQ, Hne]
                simp only [if_neg HQ, if_neg HQ']
                iintro G
                icases G with ⟨L, G⟩
                isplitl [L]
                · iexact L
                · iapply ih (Pos.succ b) NINtail
                  iexact G

theorem id2blk_zero
    (g : GEnv.t.{0}) (name : String)
    (ID : (CEnv.load_genvenv g).id2blk name = some 0) :
    ∃ gd : Any.t.{0}, ∃ g' : GEnv.t.{0}, g = (name, gd) :: g' := by
  cases g with
  | nil =>
      simp [CEnv.load_genvenv, find_idx, _find_idx] at ID
  | cons hd g =>
      rcases hd with ⟨headName, gd⟩
      unfold CEnv.load_genvenv at ID
      simp only at ID
      rw [find_idx_red] at ID
      by_cases Hname : name = headName
      · exact ⟨gd, g, by simp [Hname]⟩
      · simp only [Hname, decide_false, Bool.false_eq_true,
          ↓reduceIte] at ID
        cases Hfind : find_idx
            (fun p : String × Any.t.{0} => decide (name = p.1)) g with
        | none => simp [Hfind] at ID
        | some result =>
            rcases result with ⟨idx, pair⟩
            simp [Hfind] at ID

theorem allocated_auth_nonunit
    (p : _pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA)
    (b : block) (tg : tag) (q : Iris.Std.Qp)
    (Hvalid : Valid
      (op (α := memUR) (((p, ● a), s), c)
        (_allocated_with b tg q))) :
    a b ≠ Iris.Discrete.CMRA.unit := by
  unfold _allocated_with at Hvalid
  change memValid
    (((p • (Iris.Discrete.CMRA.unit : _pointstoRA),
       (● a) • Iris.Discrete.Auth.frag (__allocated_with b tg q)),
      s • (Iris.Discrete.CMRA.unit : _blocksizeRA)),
     c • (Iris.Discrete.CMRA.unit : _blockaddressRA)) at Hvalid
  have Hboth := Iris.Discrete.Auth.both_valid_discrete.mp Hvalid.1.1.1.2
  have Hinc := discreteFunIncludedSpec1
    (__allocated_with b tg q) a b Hboth.1
  have Hfrag : __allocated_with b tg q b =
      some (DFracAgree.Frac.mk q tg) := by
    simp [__allocated_with]
  rw [Hfrag] at Hinc
  intro HA
  rw [HA] at Hinc
  rcases Hinc with ⟨w, Hw⟩
  cases w <;> contradiction

theorem has_offset_vptr_info
    (b : block) (ofs' : ptrofs) (m : metadata) (ofs : ptrofs) :
    (_has_offset (Vptr b ofs') m ofs : iProp «Σ») ⊢
      iprop(⌜some b = m.blk ∧ ofs = ofs' ∧
        m.sz ≤ Ptrofs.max_unsigned⌝) := by
  iintro O
  iunfold _has_offset in O
  ieval (rewrite [Seal.sealing_eq]) in O
  icases O with ⟨SZ, %INFO⟩
  ipure_intro
  exact INFO

theorem size_auth_shot
    (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA)
    (b : block) (sz : _root_.Int)
    (NONUNIT : s (some b) ≠ Iris.Discrete.CMRA.unit)
    (Hvalid : Valid
      (op (α := memUR) (((● p, ● a), s), c)
        (_has_size (some b) sz))) :
    s (some b) = some (Shot sz) := by
  unfold _has_size at Hvalid
  change memValid
    ((((● p) • (Iris.Discrete.CMRA.unit : _pointstoRA),
       (● a) • (Iris.Discrete.CMRA.unit : _allocatedRA)),
      s • __has_size (some b) sz),
     c • (Iris.Discrete.CMRA.unit : _blockaddressRA)) at Hvalid
  have HsizeValid : ✓ (s (some b) • some (Shot sz)) := by
    simpa [__has_size] using Hvalid.1.1.2 (some b)
  rcases oneshot_valid_eq (s (some b)) sz HsizeValid with Hshot | Hunit
  · exact Hshot
  · exact (NONUNIT Hunit).elim

theorem capture_addr_range
    (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA)
    (mem_tgt mem_tgt' : Mem.mem) (b : block)
    (z sz : _root_.Int)
    (PERM : a b ≠ Iris.Discrete.CMRA.unit)
    (SZ : s (some b) = some (Shot sz))
    (SZPOS : 0 < sz)
    (SZMAX : sz ≤ Ptrofs.max_unsigned)
    (SIM : sim_mem (((● p, ● a), s), c) mem_tgt)
    (CAP : Mem.capture mem_tgt b z mem_tgt') :
    0 < z ∧ z ≤ Ptrofs.max_unsigned - sz := by
  have Hconc := Mem.capture_concrete mem_tgt b z mem_tgt' CAP
  cases CAP with
  | capture_intro VALID CONTENTS ACCESS NEXTBLOCK CAPTURED PREVADDR =>
      have HPERM0 := sim_allocated_perm_in_range a s mem_tgt b sz 0
        PERM SZ ⟨by omega, SZPOS⟩ (by
          rcases sim_mem_fixed_parts p a s c mem_tgt SIM with
              ⟨SIM_CNT, SIM_CONC, SIM_ALLOC, SIM_CA⟩
          exact (SIM_ALLOC (some b)).1)
      have HPERMLAST := sim_allocated_perm_in_range a s mem_tgt b sz
        (sz - 1) PERM SZ ⟨by omega, by omega⟩ (by
          rcases sim_mem_fixed_parts p a s c mem_tgt SIM with
              ⟨SIM_CNT, SIM_CONC, SIM_ALLOC, SIM_CA⟩
          exact (SIM_ALLOC (some b)).1)
      have HPERM0' : Mem.perm mem_tgt' b 0 Max Nonempty := by
        have H := Mem.perm_cur_max mem_tgt b 0 Nonempty HPERM0
        unfold Mem.perm Mem.perm_order' at H ⊢
        simpa only [← ACCESS] using H
      have HPERMLAST' : Mem.perm mem_tgt' b (sz - 1) Max Nonempty := by
        have H := Mem.perm_cur_max mem_tgt b (sz - 1) Nonempty HPERMLAST
        unfold Mem.perm Mem.perm_order' at H ⊢
        simpa only [← ACCESS] using H
      have Hrange0 := mem_tgt'.weak_valid_address_range b z 0 Hconc
        (by omega) (wordModulus_pos Ptrofs.wordsize)
        (Or.inl HPERM0')
      have Hrangesz := mem_tgt'.weak_valid_address_range b z sz Hconc
        (by omega) (by
          have Hmod := wordModulus_pos Ptrofs.wordsize
          unfold Ptrofs.max_unsigned wordMaxUnsigned at SZMAX
          unfold Ptrofs.modulus
          omega)
        (Or.inr HPERMLAST')
      cases Hrange0 with
      | in_range_intro Hlo0 Hhi0 =>
          cases Hrangesz with
          | in_range_intro Hlosz Hhisz =>
              unfold Ptrofs.modulus at Hhi0 Hhisz
              unfold Ptrofs.max_unsigned wordMaxUnsigned
              constructor <;> omega

theorem captured_equiv_prov
    (b : block) (m : metadata) (z : _root_.Int)
    (BLK : m.blk = some b) (SZPOS : 0 < m.sz)
    (ZRANGE : 0 < z ∧ z ≤ Ptrofs.max_unsigned - m.sz) :
    iprop(own (clightmemGS.clightmem_name «Σ»)
        (ULift.up (_has_base (some b) (Ptrofs.repr z)) : ClightMemRA) ∗
      own (clightmemGS.clightmem_name «Σ»)
        (ULift.up (_has_size (some b) m.sz) : ClightMemRA)) ⊢
      iprop(∃ i : ptrofs, (equiv_prov (Vptr b Ptrofs.zero)
        (Vptrofs i) m : iProp «Σ»)) := by
  iintro ⟨#BASE, #SZ⟩
  iexists Ptrofs.repr z
  iunfold equiv_prov
  ieval (rewrite [Seal.sealing_eq])
  iexists Ptrofs.zero
  isplitl [SZ]
  · iunfold _has_offset
    ieval (rewrite [Seal.sealing_eq])
    isplitl [SZ]
    · ieval (rewrite [BLK])
      iexact SZ
    · ipure_intro
      exact ⟨BLK.symm, rfl, by omega⟩
  · iunfold _has_offset
    ieval (rewrite [Seal.sealing_eq])
    isplitl [SZ]
    · ieval (rewrite [BLK])
      iexact SZ
    · ieval (simp [Vptrofs, Archi.ptr64])
      iexists Ptrofs.repr z
      isplitl [BASE]
      · ieval (rewrite [BLK])
        iexact BASE
      · ipure_intro
        have Hzbounds : 0 ≤ z ∧ z ≤ Ptrofs.max_unsigned := by
          constructor <;> omega
        have Hzrepr := Ptrofs.unsigned_repr z Hzbounds
        constructor
        · rw [Ptrofs.of_int64_to_int64 (Ptrofs.repr z)
              (by simp [Archi.ptr64]),
            Ptrofs.sub_idem]
        · constructor
          · intro Hz0
            rw [Hzrepr] at Hz0
            omega
          · rw [Hzrepr]
            omega

@[rocq_alias ClightPlusMemIAproof_capture.genv_permissions_capture]
theorem genv_permissions_capture
    (q : List String) (name : String)
    (gg g : GEnv.t.{0}) (n1 n2 : Nat)
    (p : _pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA)
    (WF : GEnv.wf g)
    (ID : (CEnv.load_genvenv g).id2blk name = some n1) :
    iprop(genv_permissions («Σ» := «Σ») q gg g
        (Pos.of_succ_nat n2) ∗
      own (clightmemGS.clightmem_name «Σ»)
        (ULift.up ((((p, ● a), s), c) : memUR) : ClightMemRA)) ⊢
      iprop(∃ m : metadata, ∃ b : block,
        own (clightmemGS.clightmem_name «Σ»)
            (ULift.up ((((p, ● a), s), c) : memUR) : ClightMemRA) ∗
        own (clightmemGS.clightmem_name «Σ»)
            (ULift.up (_allocated_with b Unfreeable ((1 : Iris.Std.Qp) / 2)) :
              ClightMemRA) ∗
        ((own (clightmemGS.clightmem_name «Σ»)
              (ULift.up (_allocated_with b Unfreeable ((1 : Iris.Std.Qp) / 2)) :
                ClightMemRA) ∗
            (∃ i : ptrofs,
              equiv_prov (Vptr (Pos.of_succ_nat (n1 + n2)) Ptrofs.zero)
                (Vptrofs i) m)) -∗
          genv_permissions (q ++ [name]) gg g (Pos.of_succ_nat n2)) ∗
        _has_offset (Vptr (Pos.of_succ_nat (n1 + n2)) Ptrofs.zero)
          m Ptrofs.zero ∗
        ⌜m.blk = some b ∧ a b ≠ Iris.Discrete.CMRA.unit⌝) := by
  induction n1 generalizing g n2 with
  | zero =>
      obtain ⟨gd, g', rfl⟩ := id2blk_zero g name ID
      have WF' : name ∉ g'.map Prod.fst ∧
          (g'.map Prod.fst).Nodup := by
        exact List.nodup_cons.mp WF
      iintro ⟨G, MEM⟩
      simp only [genv_permissions]
      cases Hcast : Any.downcast
          (T := globdef Clight.fundef Ctypes.type) gd with
      | none =>
          ieval (simp only [genv_permissions, Hcast]) in G
          icases G with %HF
          contradiction
      | some defn =>
          cases defn with
          | Gfun f =>
              ieval (simp only [genv_permissions, Hcast]) in G
              icases G with ⟨HEAD, TAIL⟩
              icases HEAD as (m) ⟨LIVE, PUB⟩
              iunfold is_alive in LIVE
              ieval (rewrite [Seal.sealing_eq]) in LIVE
              iunfold has_offset in LIVE
              cases Hblk : m.blk with
              | none =>
                  ieval (simp only [Hblk]) in LIVE
                  icases LIVE with %HF
                  contradiction
              | some b =>
                  ieval (simp only [Hblk]) in LIVE
                  icases LIVE with ⟨ALLOC, #OFF⟩
                  ihave %Hvalid := own_valid_2
                    (clightmemGS.clightmem_name «Σ»)
                    (ULift.up ((((p, ● a), s), c) : memUR) : ClightMemRA)
                    (ULift.up (_allocated_with b Unfreeable
                      ((1 : Iris.Std.Qp) / 2)) : ClightMemRA) $$ [MEM ALLOC]
                  · isplitl [MEM]
                    · iexact MEM
                    · iexact ALLOC
                  have Hvalid' : Valid
                      (op (α := memUR) (((p, ● a), s), c)
                        (_allocated_with b Unfreeable ((1 : Iris.Std.Qp) / 2))) := by
                    exact Hvalid
                  have Hnon := allocated_auth_nonunit p a s c b Unfreeable
                    ((1 : Iris.Std.Qp) / 2) Hvalid'
                  iexists m
                  iexists b
                  isplitl [MEM]
                  · iexact MEM
                  · isplitl [ALLOC]
                    · iexact ALLOC
                    · isplitl [TAIL OFF]
                      · iintro ⟨A, E⟩
                        have Hmem : name ∈ q ++ [name] := by simp
                        simp only [genv_permissions, Hcast, if_pos Hmem]
                        isplitl [A E OFF]
                        · iexists m
                          isplitl [A OFF]
                          · iunfold is_alive
                            ieval (rewrite [Seal.sealing_eq])
                            iunfold has_offset
                            simp only [Hblk]
                            isplitl [A]
                            · iexact A
                            · iexact OFF
                          · ieval (simp only [Nat.zero_add]) in E
                            iexact E
                        · iapply genv_permissions_extend q name gg g'
                            (Pos.succ (Pos.of_succ_nat n2)) WF'.1
                          iexact TAIL
                      · isplitl [OFF]
                        · ieval (simp only [Nat.zero_add])
                          iexact OFF
                        · ipure_intro
                          exact ⟨Hblk, Hnon⟩
          | Gvar v =>
              ieval (simp only [genv_permissions, Hcast]) in G
              icases G with ⟨HEAD, TAIL⟩
              icases HEAD as (m) ⟨LIVE, PUB, CONTENTS⟩
              iunfold is_alive in LIVE
              ieval (rewrite [Seal.sealing_eq]) in LIVE
              iunfold has_offset in LIVE
              cases Hblk : m.blk with
              | none =>
                  ieval (simp only [Hblk]) in LIVE
                  icases LIVE with %HF
                  contradiction
              | some b =>
                  ieval (simp only [Hblk]) in LIVE
                  icases LIVE with ⟨ALLOC, #OFF⟩
                  ihave %Hvalid := own_valid_2
                    (clightmemGS.clightmem_name «Σ»)
                    (ULift.up ((((p, ● a), s), c) : memUR) : ClightMemRA)
                    (ULift.up (_allocated_with b Unfreeable
                      ((1 : Iris.Std.Qp) / 2)) : ClightMemRA) $$ [MEM ALLOC]
                  · isplitl [MEM]
                    · iexact MEM
                    · iexact ALLOC
                  have Hvalid' : Valid
                      (op (α := memUR) (((p, ● a), s), c)
                        (_allocated_with b Unfreeable ((1 : Iris.Std.Qp) / 2))) := by
                    exact Hvalid
                  have Hnon := allocated_auth_nonunit p a s c b Unfreeable
                    ((1 : Iris.Std.Qp) / 2) Hvalid'
                  iexists m
                  iexists b
                  isplitl [MEM]
                  · iexact MEM
                  · isplitl [ALLOC]
                    · iexact ALLOC
                    · isplitl [TAIL CONTENTS OFF]
                      · iintro ⟨A, E⟩
                        have Hmem : name ∈ q ++ [name] := by simp
                        simp only [genv_permissions, Hcast, if_pos Hmem]
                        isplitl [A E CONTENTS OFF]
                        · iexists m
                          isplitl [A OFF]
                          · iunfold is_alive
                            ieval (rewrite [Seal.sealing_eq])
                            iunfold has_offset
                            simp only [Hblk]
                            isplitl [A]
                            · iexact A
                            · iexact OFF
                          · isplitl [E]
                            · ieval (simp only [Nat.zero_add]) in E
                              iexact E
                            · iexact CONTENTS
                        · iapply genv_permissions_extend q name gg g'
                            (Pos.succ (Pos.of_succ_nat n2)) WF'.1
                          iexact TAIL
                      · isplitl [OFF]
                        · ieval (simp only [Nat.zero_add])
                          iexact OFF
                        · ipure_intro
                          exact ⟨Hblk, Hnon⟩
  | succ n1 ih =>
      obtain ⟨g', h, rfl, ID'⟩ := id2blk_cons g name n1 ID
      rcases h with ⟨headName, gd⟩
      have WF' : headName ∉ g'.map Prod.fst ∧
          (g'.map Prod.fst).Nodup := by
        exact List.nodup_cons.mp WF
      have Hhead : headName ≠ name := by
        intro HEq
        subst headName
        exact WF'.1 (id2blk_in g' name n1 ID')
      have Hsucc : Pos.succ (Pos.of_succ_nat n2) =
          Pos.of_succ_nat (Nat.succ n2) := by
        change Pos.succ (Pos.ofNat n2) = Pos.ofNat (n2 + 1)
        rw [Pos.ofNat]
      have Hadd : n1 + Nat.succ n2 = Nat.succ n1 + n2 := by omega
      iintro ⟨G, MEM⟩
      cases Hcast : Any.downcast
          (T := globdef Clight.fundef Ctypes.type) gd with
      | none =>
          ieval (simp only [genv_permissions, Hcast]) in G
          icases G with %HF
          contradiction
      | some defn =>
          cases defn with
          | Gfun f =>
              ieval (simp only [genv_permissions, Hcast]) in G
              icases G with ⟨HEAD, TAIL⟩
              icases HEAD as (m) ⟨LIVE, PUB⟩
              iunfold is_alive in LIVE
              ieval (rewrite [Seal.sealing_eq]) in LIVE
              iunfold has_offset in LIVE
              cases Hblk : m.blk with
              | none =>
                  ieval (simp only [Hblk]) in LIVE
                  icases LIVE with %HF
                  contradiction
              | some b =>
                  ieval (simp only [Hblk]) in LIVE
                  icases LIVE with ⟨ALLOC, #OFF⟩
                  ieval (rewrite [Hsucc]) in TAIL
                  ihave R := ih g' (Nat.succ n2) WF'.2 ID' $$ [TAIL MEM]
                  · isplitl [TAIL]
                    · iexact TAIL
                    · iexact MEM
                  ieval (rewrite [Hadd]) in R
                  icases R as (m0) R
                  icases R as (b0) ⟨MEM0, ALLOC0, WAND0, #OFF0, %PURE0⟩
                  iexists m0
                  iexists b0
                  isplitl [MEM0]
                  · iexact MEM0
                  · isplitl [ALLOC0]
                    · iexact ALLOC0
                    · isplitl [WAND0 ALLOC PUB OFF]
                      · iintro ⟨A0, #E0⟩
                        ihave TAIL0 := WAND0 $$ [A0 E0]
                        · isplitl [A0]
                          · iexact A0
                          · iexact E0
                        ieval (rewrite [← Hsucc]) in TAIL0
                        by_cases HQ : headName ∈ q
                        · have HQ' : headName ∈ q ++ [name] := by
                            simp [HQ]
                          ieval (simp only [if_pos HQ]) in PUB
                          simp only [genv_permissions, Hcast, if_pos HQ']
                          isplitl [ALLOC PUB OFF]
                          · iexists m
                            isplitl [ALLOC OFF]
                            · iunfold is_alive
                              ieval (rewrite [Seal.sealing_eq])
                              iunfold has_offset
                              simp only [Hblk]
                              isplitl [ALLOC]
                              · iexact ALLOC
                              · iexact OFF
                            · iexact PUB
                          · iexact TAIL0
                        · have HQ' : headName ∉ q ++ [name] := by
                            simp [HQ, Hhead]
                          ieval (simp only [if_neg HQ]) in PUB
                          simp only [genv_permissions, Hcast, if_neg HQ']
                          isplitl [ALLOC PUB OFF]
                          · iexists m
                            isplitl [ALLOC OFF]
                            · iunfold is_alive
                              ieval (rewrite [Seal.sealing_eq])
                              iunfold has_offset
                              simp only [Hblk]
                              isplitl [ALLOC]
                              · iexact ALLOC
                              · iexact OFF
                            · iexact PUB
                          · iexact TAIL0
                      · isplitl [OFF0]
                        · iexact OFF0
                        · ipure_intro
                          exact PURE0
          | Gvar v =>
              ieval (simp only [genv_permissions, Hcast]) in G
              icases G with ⟨HEAD, TAIL⟩
              icases HEAD as (m) ⟨LIVE, PUB, CONTENTS⟩
              iunfold is_alive in LIVE
              ieval (rewrite [Seal.sealing_eq]) in LIVE
              iunfold has_offset in LIVE
              cases Hblk : m.blk with
              | none =>
                  ieval (simp only [Hblk]) in LIVE
                  icases LIVE with %HF
                  contradiction
              | some b =>
                  ieval (simp only [Hblk]) in LIVE
                  icases LIVE with ⟨ALLOC, #OFF⟩
                  ieval (rewrite [Hsucc]) in TAIL
                  ihave R := ih g' (Nat.succ n2) WF'.2 ID' $$ [TAIL MEM]
                  · isplitl [TAIL]
                    · iexact TAIL
                    · iexact MEM
                  ieval (rewrite [Hadd]) in R
                  icases R as (m0) R
                  icases R as (b0) ⟨MEM0, ALLOC0, WAND0, #OFF0, %PURE0⟩
                  iexists m0
                  iexists b0
                  isplitl [MEM0]
                  · iexact MEM0
                  · isplitl [ALLOC0]
                    · iexact ALLOC0
                    · isplitl [WAND0 ALLOC PUB CONTENTS OFF]
                      · iintro ⟨A0, #E0⟩
                        ihave TAIL0 := WAND0 $$ [A0 E0]
                        · isplitl [A0]
                          · iexact A0
                          · iexact E0
                        ieval (rewrite [← Hsucc]) in TAIL0
                        by_cases HQ : headName ∈ q
                        · have HQ' : headName ∈ q ++ [name] := by
                            simp [HQ]
                          ieval (simp only [if_pos HQ]) in PUB
                          simp only [genv_permissions, Hcast, if_pos HQ']
                          isplitl [ALLOC PUB CONTENTS OFF]
                          · iexists m
                            isplitl [ALLOC OFF]
                            · iunfold is_alive
                              ieval (rewrite [Seal.sealing_eq])
                              iunfold has_offset
                              simp only [Hblk]
                              isplitl [ALLOC]
                              · iexact ALLOC
                              · iexact OFF
                            · isplitl [PUB]
                              · iexact PUB
                              · iexact CONTENTS
                          · iexact TAIL0
                        · have HQ' : headName ∉ q ++ [name] := by
                            simp [HQ, Hhead]
                          ieval (simp only [if_neg HQ]) in PUB
                          simp only [genv_permissions, Hcast, if_neg HQ']
                          isplitl [ALLOC PUB CONTENTS OFF]
                          · iexists m
                            isplitl [ALLOC OFF]
                            · iunfold is_alive
                              ieval (rewrite [Seal.sealing_eq])
                              iunfold has_offset
                              simp only [Hblk]
                              isplitl [ALLOC]
                              · iexact ALLOC
                              · iexact OFF
                            · isplitl [PUB]
                              · iexact PUB
                              · iexact CONTENTS
                          · iexact TAIL0
                      · isplitl [OFF0]
                        · iexact OFF0
                        · ipure_intro
                          exact PURE0

@[rocq_alias ClightPlusMemIAproof_capture.simF_init_mem]
theorem simF_init_mem :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β)
      contextuality.open
      (MemA.t (Γ := Γ) (β := β) (τ := τ) genv SpMem)
      (MemI.t (Γ := Γ) (β := β) (τ := τ) genv)
      (Ist (genv := genv))
      (fid MemName.init_mem) := by
  cStartMemIA
  rename_i STATE WFS WFT arg
  irename: (Ist genv _) => IST
  letI hNormMaskTake :
      (X : Type 1) →
        HNormBool ((msk_scp MemA.scopes (msk_true («Σ» := «Σ»))) _ (subevent X (coreE.Take X)) ||
          SB.msk_default («Σ» := «Σ») _ (subevent X (coreE.Take X))) true := fun X =>
    { HNormBool_equal := by
        simp [msk_scp, msk_true, SB.msk_default, subevent_core_cris_eq, subevent_ag_cris_eq] }
  letI hNormMaskAssume :
      (P : iProp «Σ») →
        HNormBool ((msk_scp MemA.scopes (msk_true («Σ» := «Σ»))) _ (subevent EventUnit.{0} (agE.Assume
          P)) ||
          SB.msk_default («Σ» := «Σ») _ (subevent EventUnit.{0} (agE.Assume P))) true := fun P =>
    { HNormBool_equal := by
        simp [msk_scp, msk_true, SB.msk_default, subevent_core_cris_eq, subevent_ag_cris_eq] }
  cNormS
  iapply wsim_take_src_fspec
  iintro %«public»
  cNormS
  iapply wsim_take_src
  iintro %varg
  cNormS
  iapply wsim_assume_src
  iintro ASM
  iunfold MemA.init_mem_spec, fspec_simple, fspec_mk in ASM
  icases ASM with ⟨%Hst_src, ASM⟩
  icases ASM with ⟨%HPRE, U⟩
  rcases HPRE with ⟨Hvarg, gwf⟩
  rw [← Hst_src, Hvarg]
  simp only [Any.upcast_downcast]
  clear Hst_src Hvarg
  iunfold Ist in IST
  icases IST as (mem_tgt mem_src) ⟨MEM, %Hsim_mem, MEMOWN, INIT_RES⟩
  icases INIT_RES with (INIT_RES | INIT_RES)
  · icases INIT_RES with ⟨U2, G, #N⟩
    cNormT
    iapply wsim_tau_tgt
    cNormT
    unfold MemI.init_mem
    cNormT
    cNormT
    ihave G0 := genv_permissions_nil genv genv Pos.P1 $$ G
    istop
    let sim_goal (qs : List String) : iProp «Σ» :=
      wsim (Γ := Γ) (β := β)
        (sandbox_fnsemmap (Mod.fnsems
          (MemA.t (Γ := Γ) (β := β) (τ := τ) genv SpMem)))
        (sandbox_fnsemmap (Mod.fnsems
          (MemI.t (Γ := Γ) (β := β) (τ := τ)
            genv)))
        (Ist genv STATE)
        (∅, ∅) ibot Any.t Any.t
        (ist_with_eq (Ist genv STATE)) true true
        (SB.sandbox (msk_scp MemA.scopes (msk_true («Σ» := «Σ»)))
          (vret <- SModTr.trans (Γ := Γ) (β := β) SpMem
              (fbody_trivial ((«public»↑) : Any.t.{0})) ;;
            Vis (subevent Any.t (coreE.Choose Any.t)) fun ret =>
              Vis (subevent EventUnit
                (agE.Guarantee
                  ((MemA.init_mem_spec genv).postcond «public» vret ret)))
                fun _ => Ret ret))
        (x <-
          SB.sandbox (MemI.mask («Σ» := «Σ»))
            (SModTr.trans (Γ := Γ) (β := β)
              (∅ : specmap.{0} «Σ»)
              (ITree.iter
                (fun bs =>
                  match bs with
                  | [] => Ret (Sum.inr ())
                  | b :: bs' =>
                      ccallU MemName.capture [Vptr b Ptrofs.zero] ;;;
                      Ret (Sum.inl bs'))
                (MemI.non_static_glob genv qs))) ;;
          SB.sandbox (MemI.mask («Σ» := «Σ»))
            (SModTr.trans (Γ := Γ) (β := β)
              (∅ : specmap.{0} «Σ») (Ret (x↑))))
    change _ ⊢ sim_goal «public»
    have LOOP : ∀ (q1 q2 : List String) (mem_tgt : Mem.mem)
        (mem_src : memUR),
        q1 ++ q2 = «public» → sim_mem mem_src mem_tgt →
        iprop((Vnullptr ≃[m_null] Vnullptr) ∗
          uninit ((1 : Iris.Std.Qp) / 2) ∗
          (MemI.v_mem ↦tgt (((mem_tgt : Mem.mem)↑) : Any.t.{0})) ∗
          own (clightmemGS.clightmem_name «Σ»)
            (ULift.up mem_src : ClightMemRA) ∗
          uninit ((1 : Iris.Std.Qp) / 2) ∗
          genv_permissions q1 genv genv Pos.P1) ⊢
            sim_goal q2 := by
      intro q1 q2 mem_tgt mem_src Hq Hsim_mem
      induction q2 generalizing q1 mem_tgt mem_src with
      | nil =>
          have Hq' : q1 = «public» := by
            simpa only [List.append_nil] using Hq
          subst q1
          iintro ⟨#N, U, MEM, MEMOWN, U2, G⟩
          dsimp only [sim_goal]
          rw [MemI.non_static_glob, itreeS.unfold_iter]
          cNormT
          cNormT
          rw [ITree.on_left]
          cNormT
          cNormS
          iapply wsim_choose_src
          iexists (((() : Unit)↑) : Any.t.{0})
          cNormS
          iapply wsim_choose_src
          iexists (((() : Unit)↑) : Any.t.{0})
          cNormS
          iapply wsim_guarantee_src
          isplitl [G]
          · iunfold MemA.init_mem_spec, fspec_simple, fspec_mk
            isplitl []
            · ipure_intro
              rfl
            · isplitl []
              · ipure_intro
                rfl
              · isplitl [G]
                · iexact G
                · iexact N
          · ihave UALL := uninit_sum ((1 : Iris.Std.Qp) / 2) ((1 : Iris.Std.Qp) / 2)
            ihave UALL := UALL $$ U
            ihave UALL := UALL $$ U2
            have Hhalf : ((1 : Iris.Std.Qp) / 2) + ((1 : Iris.Std.Qp) / 2) =
                (1 : Iris.Std.Qp) := by
              exact Iris.Std.Qp.div_2 1
            ieval (rewrite [Hhalf]) in UALL
            imod update_to_init $$ UALL with INIT
            cNormS
            iapply wsim_ret
            iunfold ist_with_eq
            isplitl []
            · ipure_intro
              rfl
            · iunfold Ist
              iexists mem_tgt
              iexists mem_src
              isplitl [MEM]
              · iexact MEM
              · isplitl []
                · ipure_intro
                  exact Hsim_mem
                · isplitl [MEMOWN]
                  · iexact MEMOWN
                  · iright
                    iexact INIT
      | cons qi q2 ih =>
          iintro ⟨#N, U, MEM, MEMOWN, U2, G⟩
          cases E : (CEnv.load_genvenv genv).id2blk qi with
          | none =>
              ihave G' := genv_permissions_none q1 qi genv genv Pos.P1 E $$ G
              dsimp only [sim_goal]
              rw [MemI.non_static_glob, E]
              have Hq' : (q1 ++ [qi]) ++ q2 = «public» := by
                simpa only [List.append_assoc, List.singleton_append] using Hq
              iapply ih (q1 ++ [qi]) mem_tgt mem_src Hq' Hsim_mem
              isplitl []
              · iexact N
              · isplitl [U]
                · iexact U
                · isplitl [MEM]
                  · iexact MEM
                  · isplitl [MEMOWN]
                    · iexact MEMOWN
                    · isplitl [U2]
                      · iexact U2
                      · iexact G'
          | some n =>
              letI hNormMaskCallCapture :
                  HNormBool ((MemI.mask («Σ» := «Σ»)) _ (subevent Any.t.{0} (callE.Call (fn_name
                    MemName.capture) ((([Vptr (Pos.of_succ_nat n) Ptrofs.zero] : List val)↑) :
                    Any.t.{0}))) ||
                    SB.msk_default («Σ» := «Σ») _ (subevent Any.t.{0} (callE.Call (fn_name MemName.capture)
                      ((([Vptr (Pos.of_succ_nat n) Ptrofs.zero] : List val)↑) : Any.t.{0})))) true :=
                { HNormBool_equal := by
                    simp [MemI.mask, msk_real, msk_scp, msk_true,
                      SB.msk_default, subevent_call_cris_eq] }
              dsimp only [sim_goal]
              rw [MemI.non_static_glob, E, itreeS.unfold_iter]
              cNormT
              cNormT
              iapply wsim_tau_tgt
              have hEmptySp :
                  (∅ : specmap.{0} «Σ»).1 =
                    (∅ : GMap fname (fspec_rel.{0} «Σ»)) := by
                rfl
              rw [hEmptySp, Iris.Std.lookup_empty]
              cNormT
              iapply wsim_inline_tgt
              · unfold MemI.t SMod.to_mod Mod.fnsems SMod.fnsems MemI.Mod
                simp only [sandbox_fnsemmap_lookup, CRIS.cStart_lookup_extTreeMap_map]
                unfold MemI.fnsems
                simp (disch := decide) only [fn_name, Iris.Std.LawfulPartialMap.ofList_cons,
                  Iris.Std.lookup_insert, Iris.Std.lookup_insert_ne, Option.map]
                rfl
              unfold_cris_defs
              cNormT
              unfold SMod.fnsem_to_mod SModTr.trans_fnsem
                SModTr.HoareFun cfunU
              cNormT
              iapply wsim_tau_tgt
              cNormT
              unfold MemI.capture
              letI hNormMaskSGetMem :
                  HNormBool ((MemI.mask («Σ» := «Σ»)) _ (subevent Any.t.{0} (pgE.SGet MemI.v_mem)) ||
                    SB.msk_default («Σ» := «Σ») _ (subevent Any.t.{0} (pgE.SGet MemI.v_mem))) true :=
                { HNormBool_equal := by
                    simp [MemI.mask, MemI.scopes, MemI.v_mem, msk_real,
                      msk_scp, SB.msk_default]
                    exact bool_decide_eq_true_2 True True.intro }
              letI hNormMaskSPutMem :
                  (v : Any.t.{0}) →
                    HNormBool ((MemI.mask («Σ» := «Σ»)) _ (subevent EventUnit.{0} (pgE.SPut MemI.v_mem v))
                      ||
                      SB.msk_default («Σ» := «Σ») _ (subevent EventUnit.{0} (pgE.SPut MemI.v_mem v))) true :=
                        fun v =>
                { HNormBool_equal := by
                    simp [MemI.mask, MemI.scopes, MemI.v_mem, msk_real,
                      msk_scp, SB.msk_default]
                    exact bool_decide_eq_true_2 True True.intro }
              cNormT
              iapply wsim_sget_tgt
              isplitl [MEM]
              · iexact MEM
              · iintro MEM
                cNormT
                cases Hsim_mem with
                | sim_mem_intro _ p a s c SIM_CNT SIM_CONC SIM_ALLOC SIM_CA =>
                  ihave CAPINFO := genv_permissions_capture
                    q1 qi genv genv n 0 (● p) a s c gwf E
                      $$ [G MEMOWN]
                  · isplitl [G]
                    · rw [show Pos.of_succ_nat 0 = Pos.P1 from rfl]; iexact G
                    · iexact MEMOWN
                  icases CAPINFO as (m) CAPINFO
                  icases CAPINFO as (b) CAPINFO
                  icases CAPINFO with
                    ⟨MEMOWN, ALLOC, GWAND, #OFF, %PURE⟩
                  rcases PURE with ⟨Hblk, Halloc⟩
                  iunfold _has_offset in OFF
                  ieval (rewrite [Seal.sealing_eq]) in OFF
                  icases OFF with ⟨SZ, %OFFSET⟩
                  rcases OFFSET with ⟨Hptrblk, Hofs, Hszmax⟩
                  simp only [Nat.add_zero] at Hptrblk
                  have Hb : b = Pos.of_succ_nat n := by
                    exact (Option.some.inj (Hptrblk.trans Hblk)).symm
                  subst b
                  ieval (rewrite [Hblk]) in SZ
                  ihave %HvalidSize := own_valid_2
                    (clightmemGS.clightmem_name «Σ»)
                    (ULift.up ((((● p, ● a), s), c) : memUR) :
                      ClightMemRA)
                    (ULift.up (_has_size (some (Pos.of_succ_nat n)) m.sz) :
                      ClightMemRA) $$ [MEMOWN SZ]
                  · isplitl [MEMOWN]
                    · iexact MEMOWN
                    · iexact SZ
                  have HvalidSize' : Valid
                      (op (α := memUR) (((● p, ● a), s), c)
                        (_has_size (some (Pos.of_succ_nat n)) m.sz)) :=
                    HvalidSize
                  have Hszsrc :
                      s (some (Pos.of_succ_nat n)) = some (Shot m.sz) :=
                    size_auth_shot p a s c (Pos.of_succ_nat n) m.sz
                      (SIM_ALLOC (some (Pos.of_succ_nat n))).2.2
                      HvalidSize'
                  have Hszpos : 0 < m.sz := m.SZPOS (by simp [Hblk])
                  have Hvalidblk :
                      Mem.valid_block mem_tgt (Pos.of_succ_nat n) := by
                    by_contra Hnot
                    have Hple : Ple mem_tgt.nextblock
                        (Pos.of_succ_nat n) := by
                      unfold Mem.valid_block Plt at Hnot
                      unfold Ple
                      omega
                    have Hpending :=
                      (SIM_ALLOC (some (Pos.of_succ_nat n))).2.1 Hple
                    rw [Hszsrc] at Hpending
                    simp [Pending, Shot] at Hpending
                  cStepT
                  iintro %GRT
                  cForceT
                  isplitl []
                  · ipure_intro
                    by_contra Hnone
                    apply GRT
                    constructor
                    · exact Hvalidblk
                    · intro addr mem_tgt' Hcap
                      apply Hnone
                      exact ⟨addr, mem_tgt', Hcap⟩
                  · cNormT
                    cStepT
                    iintro %chosen
                    rcases chosen with ⟨⟨⟨z, mem_tgt'⟩, HCAP⟩⟩
                    have Hzrange :
                        0 < z ∧ z ≤ Ptrofs.max_unsigned - m.sz :=
                      capture_addr_range p a s c mem_tgt mem_tgt'
                        (Pos.of_succ_nat n) z m.sz Halloc Hszsrc Hszpos
                        Hszmax
                        (sim_mem.sim_mem_intro mem_tgt p a s c SIM_CNT
                          SIM_CONC SIM_ALLOC SIM_CA)
                        HCAP
                    let c' : _blockaddressRA :=
                      update c (some (Pos.of_succ_nat n))
                        (some (Shot (Ptrofs.repr z)))
                    let mem_src' : memUR := (((● p, ● a), s), c')
                    have Hupdate := capture_progress p a s c mem_tgt mem_tgt'
                      (Pos.of_succ_nat n) z Unfreeable ((1 : Iris.Std.Qp) / 2)
                      m.sz Halloc ⟨Hszsrc, Hszpos⟩
                      (sim_mem.sim_mem_intro mem_tgt p a s c SIM_CNT
                        SIM_CONC SIM_ALLOC SIM_CA)
                      HCAP
                    ihave MEMALL : own (clightmemGS.clightmem_name «Σ»)
                        ((ULift.up ((((● p, ● a), s), c) : memUR) :
                            ClightMemRA) •
                          ULift.up (_allocated_with (Pos.of_succ_nat n)
                            Unfreeable ((1 : Iris.Std.Qp) / 2))) $$ [MEMOWN ALLOC]
                    · ieval (rewrite [own_op])
                      isplitl [MEMOWN]
                      · iexact MEMOWN
                      · iexact ALLOC
                    have HupdateLift :
                        ((ULift.up ((((● p, ● a), s), c) : memUR) : ClightMemRA) •
                          ULift.up (_allocated_with (Pos.of_succ_nat n) Unfreeable ((1 : Iris.Std.Qp) / 2))) ~~>₀
                        ((ULift.up mem_src' : ClightMemRA) •
                          (ULift.up (_allocated_with (Pos.of_succ_nat n) Unfreeable ((1 : Iris.Std.Qp) / 2)) •
                            ULift.up (_has_base (some (Pos.of_succ_nat n)) (Ptrofs.repr z)))) := by
                      have Hpre :
                          Iris.Discrete.CMRA.op (α := memUR) (((● p, ● a), s), c)
                              (_allocated_with (Pos.of_succ_nat n) Unfreeable ((1 : Iris.Std.Qp) / 2)) =
                            ((((Iris.Discrete.Auth.authFull p,
                              (Iris.Discrete.Auth.authFull a : _allocatedRA) •
                                Iris.Discrete.Auth.frag (__allocated_with (Pos.of_succ_nat n) Unfreeable ((1 : Iris.Std.Qp) / 2))),
                              s), c) : memUR) := by
                        unfold _allocated_with
                        rw [← memUR_op]
                        simp only [Iris.Discrete.CMRA.unit_left_id, Iris.Discrete.CMRA.unit_right_id]
                      rw [← Hpre] at Hupdate
                      exact ulift_update Hupdate
                    imod (own_update (clightmemGS.clightmem_name «Σ»)
                      HupdateLift) $$ MEMALL with MEMALL
                    ieval (rewrite [own_op, own_op]) in MEMALL
                    icases MEMALL with ⟨MEMOWN, ALLOC, #BASE⟩
                    have Hsim_mem' : sim_mem mem_src' mem_tgt' := by
                      unfold mem_src' c'
                      exact capture_match p a s c mem_tgt mem_tgt'
                        (Pos.of_succ_nat n) z m.sz Halloc
                        ⟨Hszsrc, Hszpos⟩
                        (sim_mem.sim_mem_intro mem_tgt p a s c SIM_CNT
                          SIM_CONC SIM_ALLOC SIM_CA)
                        HCAP
                    ihave EQUIV := captured_equiv_prov
                      (Pos.of_succ_nat n) m z Hblk Hszpos Hzrange
                        $$ [BASE SZ]
                    · isplitl [BASE]
                      · iexact BASE
                      · iexact SZ
                    ieval (simp only [Nat.add_zero]) in GWAND
                    ihave G' := GWAND $$ [ALLOC EQUIV]
                    · isplitl [ALLOC]
                      · iexact ALLOC
                      · iexact EQUIV
                    cNormT
                    iapply wsim_sput_tgt
                    isplitl [MEM]
                    · iexact MEM
                    · iintro MEM
                      cNormT
                      iapply wsim_tau_tgt
                      cNormT
                      rw [ITree.on_left]
                      cNormT
                      iapply wsim_tau_tgt
                      cNormT
                      have Hq' : (q1 ++ [qi]) ++ q2 = «public» := by
                        simpa only [List.append_assoc,
                          List.singleton_append] using Hq
                      iapply ih (q1 ++ [qi]) mem_tgt' mem_src' Hq'
                        Hsim_mem'
                      isplitl []
                      · iexact N
                      · isplitl [U]
                        · iexact U
                        · isplitl [MEM]
                          · iexact MEM
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · isplitl [U2]
                              · iexact U2
                              · ieval (rewrite [show Pos.of_succ_nat 0 = Pos.P1 from rfl]) in G'; iexact G'
    istart
    iintro R
    icases R with ⟨R, G⟩
    icases R with ⟨R, #N⟩
    icases R with ⟨R, U2⟩
    icases R with ⟨R, MEMOWN⟩
    icases R with ⟨U, MEM⟩
    iapply LOOP [] «public» mem_tgt mem_src (by simp) Hsim_mem
    isplitl []
    · iexact N
    · isplitl [U]
      · iexact U
      · isplitl [MEM]
        · iexact MEM
        · isplitl [MEMOWN]
          · iexact MEMOWN
          · isplitl [U2]
            · iexact U2
            · iexact G
  · icases INIT_RES with INIT
    ihave CONTRA := uninit_init_contra ((1 : Iris.Std.Qp) / 2)
    ihave CONTRA := CONTRA $$ U
    ihave %HF := CONTRA $$ INIT
    contradiction

@[rocq_alias ClightPlusMemIAproof_capture.simF_capture]
theorem simF_capture :
    ⊢@{iProp «Σ»} ISim.sim_fun (Γ := Γ) (β := β)
      contextuality.open
      (MemA.t (Γ := Γ) (β := β) (τ := τ) genv SpMem)
      (MemI.t (Γ := Γ) (β := β) (τ := τ) genv)
      (Ist (genv := genv))
      (fid MemName.capture) := by
  cStartMemIA
  irename: (Ist genv _) => IST
  letI hNormMaskTake :
      (X : Type 1) →
        HNormBool ((msk_scp MemA.scopes (msk_true («Σ» := «Σ»))) _ (subevent X (coreE.Take X)) ||
          SB.msk_default («Σ» := «Σ») _ (subevent X (coreE.Take X))) true := fun X =>
    { HNormBool_equal := by
        simp [msk_scp, msk_true, SB.msk_default, subevent_core_cris_eq, subevent_ag_cris_eq] }
  letI hNormMaskAssume :
      (P : iProp «Σ») →
        HNormBool ((msk_scp MemA.scopes (msk_true («Σ» := «Σ»))) _ (subevent EventUnit.{0} (agE.Assume
          P)) ||
          SB.msk_default («Σ» := «Σ») _ (subevent EventUnit.{0} (agE.Assume P))) true := fun P =>
    { HNormBool_equal := by
        simp [msk_scp, msk_true, SB.msk_default, subevent_core_cris_eq, subevent_ag_cris_eq] }
  letI hNormMaskSGetMem :
      HNormBool ((MemI.mask («Σ» := «Σ»)) _ (subevent Any.t.{0} (pgE.SGet MemI.v_mem)) ||
        SB.msk_default («Σ» := «Σ») _ (subevent Any.t.{0} (pgE.SGet MemI.v_mem))) true :=
    { HNormBool_equal := by
        simp [MemI.mask, MemI.scopes, MemI.v_mem, msk_real, msk_scp,
          SB.msk_default]
        exact bool_decide_eq_true_2 True True.intro }
  letI hNormMaskSPutMem :
      (v : Any.t.{0}) →
        HNormBool ((MemI.mask («Σ» := «Σ»)) _ (subevent EventUnit.{0} (pgE.SPut MemI.v_mem v)) ||
          SB.msk_default («Σ» := «Σ») _ (subevent EventUnit.{0} (pgE.SPut MemI.v_mem v))) true := fun v
            =>
    { HNormBool_equal := by
        simp [MemI.mask, MemI.scopes, MemI.v_mem, msk_real, msk_scp,
          SB.msk_default]
        exact bool_decide_eq_true_2 True True.intro }
  cNormS
  iapply wsim_take_src_fspec
  iintro %u
  cNormS
  iapply wsim_take_src
  iintro %varg
  cNormS
  iapply wsim_assume_src
  iintro ASM
  rcases u with u | u
  · iunfold MemA.capture_spec, add_fspec, MemA.capture_spec0,
      fspec_simple, fspec_mk in ASM
    icases ASM with ⟨%Hst_src, %Hvarg⟩
    rcases u with ⟨⟩
    rw [← Hst_src, Hvarg]
    simp only [Any.upcast_downcast]
    clear Hst_src Hvarg
    iunfold Ist in IST
    icases IST as (mem_tgt mem_src) ⟨MEM, %Hsim_mem, MEMOWN, INIT⟩
    cNormT
    iapply wsim_tau_tgt
    cNormT
    unfold MemI.capture
    cNormT
    iapply wsim_sget_tgt
    isplitl [MEM]
    · iexact MEM
    · iintro MEM
      simp only [Vnullptr, Archi.ptr64, if_true]
      cNormT
      cNormS
      iapply wsim_choose_src
      iexists (((Vnullptr : val)↑) : Any.t.{0})
      cNormS
      iapply wsim_choose_src
      iexists (((Vnullptr : val)↑) : Any.t.{0})
      cNormS
      iapply wsim_guarantee_src
      isplitl []
      · simp only [MemA.capture_spec, add_fspec,
          MemA.capture_spec0, fspec_simple, fspec_mk]
        ipure_intro
        constructor <;> trivial
      · cNormS
        cNormT
        iapply wsim_ret
        iunfold ist_with_eq
        isplitl []
        · ipure_intro
          simp [Vnullptr, Archi.ptr64]
        · iunfold Ist
          iexists mem_tgt
          iexists mem_src
          isplitl [MEM]
          · iexact MEM
          · isplitl []
            · ipure_intro
              exact Hsim_mem
            · isplitl [MEMOWN]
              · iexact MEMOWN
              · ieval (rewrite [show Vlong Int64.zero = Vnullptr by
                    simp [Vnullptr, Archi.ptr64]]) in INIT
                iexact INIT
  · rcases u with u | u
    · iunfold MemA.capture_spec, add_fspec, MemA.capture_spec1,
        fspec_simple, fspec_mk in ASM
      icases ASM with ⟨%Hst_src, ASM⟩
      rcases u with ⟨vaddr, m, q, ofs, tg⟩
      icases ASM with ⟨%Hvarg, LIVE⟩
      rw [← Hst_src, Hvarg]
      simp only [Any.upcast_downcast]
      clear Hst_src Hvarg
      iunfold Ist in IST
      icases IST as (mem_tgt mem_src) ⟨MEM, %Hsim_mem, MEMOWN, INIT⟩
      cNormT
      iapply wsim_tau_tgt
      cNormT
      unfold MemI.capture
      cNormT
      iapply wsim_sget_tgt
      isplitl [MEM]
      · iexact MEM
      · iintro MEM
        cNormT
        ihave %Hptr := live_is_ptr_ofs vaddr m tg q ofs $$ LIVE
        cases vaddr with
        | Vundef => simp [is_ptr_val] at Hptr
        | Vint i => simp [is_ptr_val, Archi.ptr64] at Hptr
        | Vlong i =>
          simp only [Archi.ptr64, if_true]
          cNormT
          ihave LIVE_EQ := equiv_refl_live m
            (Val.subl (Vlong i) (Vptrofs ofs)) tg q $$ LIVE
          icases LIVE_EQ with ⟨LIVE, #EQUIV⟩
          ihave #EQUIV := equiv_slide
            (Val.subl (Vlong i) (Vptrofs ofs))
            (Val.subl (Vlong i) (Vptrofs ofs)) m ofs $$ EQUIV
          have Hrestore :
              Val.addl (Val.subl (Vlong i) (Vptrofs ofs))
                  (Vptrofs ofs) = Vlong i := by
            simp only [Val.subl, Vptrofs, Archi.ptr64, if_true,
              Val.addl, val.Vlong.injEq]
            rw [Int64.sub_add_opp, Int64.add_assoc,
              Int64.add_commut (Int64.neg (Ptrofs.to_int64 ofs)),
              Int64.add_neg_zero, Int64.add_zero]
          ieval (rewrite [Hrestore]) in EQUIV
          have Hret : Vptrofs (Ptrofs.of_int64 i) = Vlong i := by
            simp only [Vptrofs, Archi.ptr64, if_true, val.Vlong.injEq]
            exact Ptrofs.to_int64_of_int64 i (by simp [Archi.ptr64])
          cNormS
          iapply wsim_choose_src
          iexists (((Vptrofs (Ptrofs.of_int64 i) : val)↑) : Any.t.{0})
          cNormS
          iapply wsim_choose_src
          iexists (((Vptrofs (Ptrofs.of_int64 i) : val)↑) : Any.t.{0})
          cNormS
          iapply wsim_guarantee_src
          isplitl [LIVE EQUIV]
          · simp only [MemA.capture_spec, add_fspec,
              MemA.capture_spec1, fspec_simple, fspec_mk]
            isplitl []
            · ipure_intro
              trivial
            · iexists Ptrofs.of_int64 i
              isplitl []
              · ipure_intro
                rfl
              · isplitl [LIVE]
                · iexact LIVE
                · ieval (rewrite [Hret])
                  iexact EQUIV
          · cNormS
            cNormT
            iapply wsim_ret
            iunfold ist_with_eq
            isplitl []
            · ipure_intro
              exact congrArg Any.upcast Hret
            · iunfold Ist
              iexists mem_tgt
              iexists mem_src
              isplitl [MEM]
              · iexact MEM
              · isplitl []
                · ipure_intro
                  exact Hsim_mem
                · isplitl [MEMOWN]
                  · iexact MEMOWN
                  · iexact INIT
        | Vfloat f => simp [is_ptr_val] at Hptr
        | Vsingle f => simp [is_ptr_val] at Hptr
        | Vptr b i =>
          cNormT
          ihave HAS := live_offset_exchage (Vptr b i) m tg q ofs $$ LIVE
          iunfold has_offset in HAS
          cases Hblk : m.blk with
          | none =>
              ieval (simp [Hblk]) in HAS
              icases HAS with %HF
              contradiction
          | some b' =>
              ieval (simp [Hblk]) in HAS
              icases HAS with ⟨ALLOC, #OFF⟩
              ihave %HOFF := has_offset_vptr_info b i m ofs $$ OFF
              rcases HOFF with ⟨Hptrblk, Hofs, Hszmax⟩
              have Hb : b = b' := Option.some.inj (Hptrblk.trans Hblk)
              subst b'
              have Hi : i = ofs := Hofs.symm
              subst i
              ihave OFFS := _has_offset_dup (Vptr b ofs) m ofs $$ OFF
              icases OFFS with ⟨OFF_SEM, #OFF_POST⟩
              iunfold _has_offset in OFF_SEM
              ieval (rewrite [Seal.sealing_eq]) in OFF_SEM
              icases OFF_SEM with ⟨SZ, %_INFO⟩
              ieval (rewrite [Hblk]) in SZ
              cases Hsim_mem with
              | sim_mem_intro _ p a s c SIM_CNT SIM_CONC SIM_ALLOC SIM_CA =>
                ihave %HvalidAlloc := own_valid_2
                  (clightmemGS.clightmem_name «Σ»)
                  (ULift.up ((((● p, ● a), s), c) : memUR) :
                    ClightMemRA)
                  (ULift.up (_allocated_with b tg q) : ClightMemRA)
                    $$ [MEMOWN ALLOC]
                · isplitl [MEMOWN]
                  · iexact MEMOWN
                  · iexact ALLOC
                have HvalidAlloc' : Valid
                    (op (α := memUR) (((● p, ● a), s), c)
                      (_allocated_with b tg q)) := HvalidAlloc
                have Halloc : a b ≠ Iris.Discrete.CMRA.unit :=
                  allocated_auth_nonunit (● p) a s c b tg q HvalidAlloc'
                ihave %HvalidSize := own_valid_2
                  (clightmemGS.clightmem_name «Σ»)
                  (ULift.up ((((● p, ● a), s), c) : memUR) :
                    ClightMemRA)
                  (ULift.up (_has_size (some b) m.sz) : ClightMemRA)
                    $$ [MEMOWN SZ]
                · isplitl [MEMOWN]
                  · iexact MEMOWN
                  · iexact SZ
                have HvalidSize' : Valid
                    (op (α := memUR) (((● p, ● a), s), c)
                      (_has_size (some b) m.sz)) := HvalidSize
                have Hszsrc : s (some b) = some (Shot m.sz) :=
                  size_auth_shot p a s c b m.sz
                    (SIM_ALLOC (some b)).2.2 HvalidSize'
                have Hszpos : 0 < m.sz := m.SZPOS (by simp [Hblk])
                have Hvalidblk : Mem.valid_block mem_tgt b := by
                  by_contra Hnot
                  have Hple : Ple mem_tgt.nextblock b := by
                    unfold Mem.valid_block Plt at Hnot
                    unfold Ple
                    omega
                  have Hpending := (SIM_ALLOC (some b)).2.1 Hple
                  rw [Hszsrc] at Hpending
                  simp [Pending, Shot] at Hpending
                cStepT
                iintro %GRT
                cForceT
                isplitl []
                · ipure_intro
                  by_contra Hnone
                  apply GRT
                  constructor
                  · exact Hvalidblk
                  · intro addr mem_tgt' Hcap
                    apply Hnone
                    exact ⟨addr, mem_tgt', Hcap⟩
                · cNormT
                  cStepT
                  iintro %chosen
                  rcases chosen with ⟨⟨⟨z, mem_tgt'⟩, HCAP⟩⟩
                  have Hzrange :
                      0 < z ∧ z ≤ Ptrofs.max_unsigned - m.sz :=
                    capture_addr_range p a s c mem_tgt mem_tgt' b z m.sz
                      Halloc Hszsrc Hszpos Hszmax
                      (sim_mem.sim_mem_intro mem_tgt p a s c SIM_CNT
                        SIM_CONC SIM_ALLOC SIM_CA)
                      HCAP
                  let c' : _blockaddressRA :=
                    update c (some b) (some (Shot (Ptrofs.repr z)))
                  let mem_src' : memUR := (((● p, ● a), s), c')
                  have Hupdate := capture_progress p a s c mem_tgt mem_tgt'
                    b z tg q m.sz Halloc ⟨Hszsrc, Hszpos⟩
                    (sim_mem.sim_mem_intro mem_tgt p a s c SIM_CNT
                      SIM_CONC SIM_ALLOC SIM_CA)
                    HCAP
                  ihave MEMALL : own (clightmemGS.clightmem_name «Σ»)
                      ((ULift.up ((((● p, ● a), s), c) : memUR) :
                          ClightMemRA) •
                        ULift.up (_allocated_with b tg q)) $$ [MEMOWN ALLOC]
                  · ieval (rewrite [own_op])
                    isplitl [MEMOWN]
                    · iexact MEMOWN
                    · iexact ALLOC
                  have HupdateLift :
                      ((ULift.up ((((● p, ● a), s), c) : memUR) : ClightMemRA) •
                        ULift.up (_allocated_with b tg q)) ~~>₀
                      ((ULift.up mem_src' : ClightMemRA) •
                        (ULift.up (_allocated_with b tg q) •
                          ULift.up (_has_base (some b) (Ptrofs.repr z)))) := by
                    have Hpre :
                        Iris.Discrete.CMRA.op (α := memUR) (((● p, ● a), s), c)
                            (_allocated_with b tg q) =
                          ((((Iris.Discrete.Auth.authFull p,
                            (Iris.Discrete.Auth.authFull a : _allocatedRA) •
                              Iris.Discrete.Auth.frag (__allocated_with b tg q)),
                            s), c) : memUR) := by
                      unfold _allocated_with
                      rw [← memUR_op]
                      simp only [Iris.Discrete.CMRA.unit_left_id, Iris.Discrete.CMRA.unit_right_id]
                    rw [← Hpre] at Hupdate
                    exact ulift_update Hupdate
                  imod (own_update (clightmemGS.clightmem_name «Σ»)
                    HupdateLift) $$ MEMALL with MEMALL
                  ieval (rewrite [own_op, own_op]) in MEMALL
                  icases MEMALL with ⟨MEMOWN, ALLOC, #BASE⟩
                  have Hsim_mem' : sim_mem mem_src' mem_tgt' := by
                    unfold mem_src' c'
                    exact capture_match p a s c mem_tgt mem_tgt' b z
                      m.sz Halloc ⟨Hszsrc, Hszpos⟩
                      (sim_mem.sim_mem_intro mem_tgt p a s c SIM_CNT
                        SIM_CONC SIM_ALLOC SIM_CA)
                      HCAP
                  ihave #INT_ZERO : iprop(
                      _has_offset (Vptrofs (Ptrofs.repr z)) m
                        Ptrofs.zero) $$ [BASE SZ]
                  · iunfold _has_offset
                    ieval (rewrite [Seal.sealing_eq])
                    isplitl [SZ]
                    · ieval (rewrite [Hblk])
                      iexact SZ
                    · ieval (simp [Vptrofs, Archi.ptr64])
                      iexists Ptrofs.repr z
                      isplitl [BASE]
                      · ieval (rewrite [Hblk])
                        iexact BASE
                      · ipure_intro
                        have Hzbounds :
                            0 ≤ z ∧ z ≤ Ptrofs.max_unsigned := by
                          constructor <;> omega
                        have Hzrepr := Ptrofs.unsigned_repr z Hzbounds
                        constructor
                        · rw [Ptrofs.of_int64_to_int64 (Ptrofs.repr z)
                              (by simp [Archi.ptr64]),
                            Ptrofs.sub_idem]
                        · constructor
                          · intro Hz0
                            rw [Hzrepr] at Hz0
                            omega
                          · rw [Hzrepr]
                            omega
                  ihave #INT_OFF := _has_offset_slide
                    (Vptrofs (Ptrofs.repr z)) m Ptrofs.zero ofs
                      $$ INT_ZERO
                  have Hptr64 : Archi.ptr64 = true := by
                    simp [Archi.ptr64]
                  have HvalAdd :
                      Val.addl (Vptrofs (Ptrofs.repr z))
                          (Vptrofs ofs) =
                        Vptrofs (Ptrofs.add (Ptrofs.repr z) ofs) := by
                    simp only [Vptrofs, Hptr64, if_true, Val.addl,
                      val.Vlong.injEq]
                    calc
                      Int64.add (Ptrofs.to_int64 (Ptrofs.repr z))
                          (Ptrofs.to_int64 ofs) =
                          Ptrofs.to_int64
                            (Ptrofs.of_int64
                              (Int64.add
                                (Ptrofs.to_int64 (Ptrofs.repr z))
                                (Ptrofs.to_int64 ofs))) :=
                        (Ptrofs.to_int64_of_int64 _ Hptr64).symm
                      _ = Ptrofs.to_int64
                            (Ptrofs.add (Ptrofs.repr z) ofs) := by
                        congr 1
                        rw [← ptrofs_int64_add _ ofs Hptr64,
                          Ptrofs.of_int64_to_int64 _ Hptr64]
                  ieval (rewrite [Ptrofs.add_zero_l, HvalAdd]) in INT_OFF
                  ihave #EQUIV_POST : iprop(
                      equiv_prov (Vptr b ofs)
                        (Vptrofs
                          (Ptrofs.add (Ptrofs.repr z) ofs)) m)
                        $$ [OFF_POST INT_OFF]
                  · iunfold equiv_prov
                    ieval (rewrite [Seal.sealing_eq])
                    iexists ofs
                    isplitl [OFF_POST]
                    · iexact OFF_POST
                    · iexact INT_OFF
                  ihave LIVE_POST : iprop(is_alive m tg q
                      (Val.subl (Vptr b ofs) (Vptrofs ofs)))
                        $$ [ALLOC OFF_POST]
                  · iapply (live_offset_exchage_rev
                      (Vptr b ofs) m tg q ofs)
                    iunfold has_offset
                    ieval (simp [Hblk])
                    isplitl [ALLOC]
                    · iexact ALLOC
                    · iexact OFF_POST
                  have Haddr :
                      Ptrofs.add (Ptrofs.repr z) ofs =
                        Ptrofs.repr (z + Ptrofs.unsigned ofs) := by
                    rw [Ptrofs.add_unsigned]
                    congr 1
                    rw [Ptrofs.unsigned_repr]
                    constructor <;> omega
                  cNormT
                  iapply wsim_sput_tgt
                  isplitl [MEM]
                  · iexact MEM
                  · iintro MEM
                    cNormT
                    cNormS
                    iapply wsim_choose_src
                    iexists (((Vptrofs
                      (Ptrofs.add (Ptrofs.repr z) ofs) : val)↑) :
                        Any.t.{0})
                    cNormS
                    iapply wsim_choose_src
                    iexists (((Vptrofs
                      (Ptrofs.add (Ptrofs.repr z) ofs) : val)↑) :
                        Any.t.{0})
                    cNormS
                    iapply wsim_guarantee_src
                    isplitl [LIVE_POST EQUIV_POST]
                    · simp only [MemA.capture_spec, add_fspec,
                        MemA.capture_spec1, fspec_simple, fspec_mk]
                      isplitl []
                      · ipure_intro
                        trivial
                      · iexists Ptrofs.add (Ptrofs.repr z) ofs
                        isplitl []
                        · ipure_intro
                          rfl
                        · isplitl [LIVE_POST]
                          · iexact LIVE_POST
                          · iexact EQUIV_POST
                    · cNormS
                      cNormT
                      iapply wsim_ret
                      iunfold ist_with_eq
                      isplitl []
                      · ipure_intro
                        exact congrArg
                          (fun v : val => ((v↑) : Any.t.{0}))
                          (congrArg Vptrofs Haddr)
                      · iunfold Ist
                        iexists mem_tgt'
                        iexists mem_src'
                        isplitl [MEM]
                        · iexact MEM
                        · isplitl []
                          · ipure_intro
                            exact Hsim_mem'
                          · isplitl [MEMOWN]
                            · iexact MEMOWN
                            · iexact INIT
    · exact PEmpty.elim u
end ClightPlusMemIAproof_capture

end

end ClightPlus
