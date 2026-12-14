/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Mem.ClightPlusMemI
public import ClightPlus.Mem.IA.ClightPlusMemIAproofHeader
public import CRIS.Simulations.MSim.SimNotations
public import CRIS.Simulations.MSim.TacticsInit
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Concrete-to-abstract pointer-comparison proof

Lean port of `mem/ClightPlusMemIAproof_cmpptr.v`.
-/

namespace ClightPlus

open CRIS itreeS
open Iris BI Iris.Discrete Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.iris.style.nameCheck false
set_option maxHeartbeats 12000000

noncomputable section

namespace ClightPlusMemIAproof_cmpptr

theorem allocated_perm
    (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA)
    (mem_tgt : Mem.mem)
    (SIM_ALLOC : ∀ ob,
      match ob with
      | some b =>
          sim_allocated (a b) (s (some b))
              (PMap.get b mem_tgt.mem_access)
              (PMap.get b mem_tgt.mem_contents) ∧
            (Ple mem_tgt.nextblock b → s (some b) = some Pending) ∧
            s (some b) ≠ Iris.Discrete.CMRA.unit
      | none => s none = some (Shot 0))
    (b : block) (tg : tag) (q : Iris.Std.Qp) (sz z : _root_.Int)
    (HvalidAlloc : Valid
      (op (α := memUR) (((● p, ● a), s), c)
        (_allocated_with b tg q)))
    (HvalidSize : Valid
      (op (α := memUR) (((● p, ● a), s), c)
        (_has_size (some b) sz)))
    (Hszpos : 0 < sz)
    (Hz : 0 ≤ z ∧ z < sz) :
    Mem.perm mem_tgt b z Cur Nonempty := by
  unfold _allocated_with at HvalidAlloc
  change memValid
    ((((● p) • (Iris.Discrete.CMRA.unit : _pointstoRA),
       (● a) • Iris.Discrete.Auth.frag (__allocated_with b tg q)),
      s • (Iris.Discrete.CMRA.unit : _blocksizeRA)),
     c • (Iris.Discrete.CMRA.unit : _blockaddressRA)) at HvalidAlloc
  have Hboth := Iris.Discrete.Auth.both_valid_discrete.mp HvalidAlloc.1.1.1.2
  have Hinc := discreteFunIncludedSpec1
    (__allocated_with b tg q) a b Hboth.1
  have Hfrag : __allocated_with b tg q b =
      some (DFracAgree.Frac.mk q tg) := by
    simp [__allocated_with]
  rw [Hfrag] at Hinc
  have Hanonunit : a b ≠ Iris.Discrete.CMRA.unit := by
    intro HA
    rw [HA] at Hinc
    rcases Hinc with ⟨w, Hw⟩
    cases w <;> contradiction
  unfold _has_size at HvalidSize
  change memValid
    ((((● p) • (Iris.Discrete.CMRA.unit : _pointstoRA),
       (● a) • (Iris.Discrete.CMRA.unit : _allocatedRA)),
      s • __has_size (some b) sz),
     c • (Iris.Discrete.CMRA.unit : _blockaddressRA)) at HvalidSize
  have HsizeValid : ✓ (s (some b) • some (Shot sz)) := by
    simpa [__has_size] using HvalidSize.1.1.2 (some b)
  have HSIZE_OR := oneshot_valid_eq (s (some b)) sz HsizeValid
  have HSIZE : s (some b) = some (Shot sz) := by
    rcases HSIZE_OR with HSIZE | HSIZE
    · exact HSIZE
    · exact ((SIM_ALLOC (some b)).2.2 HSIZE).elim
  have SIM_ALLOC_b := (SIM_ALLOC (some b)).1
  cases SIM_ALLOC_b with
  | sim_allocated_empty RES =>
      exact (Hanonunit RES).elim
  | sim_allocated_nonempty q' tag' size init minp
      RES SRES DYNAMIC COMMON Qwf Qnonempty Qfree
      PERMinrange PERMoutrange =>
      have Hshot := Option.some.inj (SRES.symm.trans HSIZE)
      have Hsize : size = sz :=
        Agree.toAgree_inj (Csum.inr.inj Hshot)
      subst size
      have Hinit : init ≤ 0 := by
        cases tag' with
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
      obtain ⟨perm, HPERM, Horder⟩ :=
        PERMinrange z ⟨by omega, Hz.2⟩
      unfold Mem.perm Mem.perm_order'
      rw [HPERM]
      exact perm_order_trans perm minp Nonempty Horder
        (perm_any_N minp)

theorem allocated_valid_pointer
    (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA)
    (mem_tgt : Mem.mem)
    (SIM_ALLOC : ∀ ob,
      match ob with
      | some b =>
          sim_allocated (a b) (s (some b))
              (PMap.get b mem_tgt.mem_access)
              (PMap.get b mem_tgt.mem_contents) ∧
            (Ple mem_tgt.nextblock b → s (some b) = some Pending) ∧
            s (some b) ≠ Iris.Discrete.CMRA.unit
      | none => s none = some (Shot 0))
    (b : block) (tg : tag) (q : Iris.Std.Qp) (sz : _root_.Int)
    (ofs : ptrofs)
    (HvalidAlloc : Valid
      (op (α := memUR) (((● p, ● a), s), c)
        (_allocated_with b tg q)))
    (HvalidSize : Valid
      (op (α := memUR) (((● p, ● a), s), c)
        (_has_size (some b) sz)))
    (Hvalid : Ptrofs.unsigned ofs < sz) :
    Mem.valid_pointer mem_tgt b (Ptrofs.unsigned ofs) = true := by
  have Hofs0 := (Ptrofs.unsigned_range ofs).1
  apply (Mem.valid_pointer_nonempty_perm mem_tgt b
    (Ptrofs.unsigned ofs)).mpr
  apply allocated_perm p a s c mem_tgt SIM_ALLOC b tg q sz
    (Ptrofs.unsigned ofs) HvalidAlloc HvalidSize
  · omega
  · exact ⟨Hofs0, Hvalid⟩

theorem allocated_weak_valid_pointer
    (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (c : _blockaddressRA)
    (mem_tgt : Mem.mem)
    (SIM_ALLOC : ∀ ob,
      match ob with
      | some b =>
          sim_allocated (a b) (s (some b))
              (PMap.get b mem_tgt.mem_access)
              (PMap.get b mem_tgt.mem_contents) ∧
            (Ple mem_tgt.nextblock b → s (some b) = some Pending) ∧
            s (some b) ≠ Iris.Discrete.CMRA.unit
      | none => s none = some (Shot 0))
    (b : block) (tg : tag) (q : Iris.Std.Qp) (sz : _root_.Int)
    (ofs : ptrofs)
    (HvalidAlloc : Valid
      (op (α := memUR) (((● p, ● a), s), c)
        (_allocated_with b tg q)))
    (HvalidSize : Valid
      (op (α := memUR) (((● p, ● a), s), c)
        (_has_size (some b) sz)))
    (Hszpos : 0 < sz)
    (Hweak : Ptrofs.unsigned ofs ≤ sz) :
    Mem.weak_valid_pointer mem_tgt b (Ptrofs.unsigned ofs) = true := by
  by_cases Hlt : Ptrofs.unsigned ofs < sz
  · have Hvp := allocated_valid_pointer p a s c mem_tgt SIM_ALLOC
      b tg q sz ofs HvalidAlloc HvalidSize Hlt
    simp [Mem.weak_valid_pointer, Hvp]
  · have Heq : Ptrofs.unsigned ofs = sz := by omega
    have Hperm := allocated_perm p a s c mem_tgt SIM_ALLOC
      b tg q sz (Ptrofs.unsigned ofs - 1) HvalidAlloc HvalidSize
      Hszpos ⟨by omega, by omega⟩
    have Hvp := (Mem.valid_pointer_nonempty_perm mem_tgt b
      (Ptrofs.unsigned ofs - 1)).mpr Hperm
    simp [Mem.weak_valid_pointer, Hvp]

end ClightPlusMemIAproof_cmpptr

end

end ClightPlus
