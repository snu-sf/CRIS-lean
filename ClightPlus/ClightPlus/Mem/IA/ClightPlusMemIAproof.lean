/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Mem.IA.ClightPlusMemIAproofSalloc
public import ClightPlus.Mem.IA.ClightPlusMemIAproofSfree
public import ClightPlus.Mem.IA.ClightPlusMemIAproofLoad
public import ClightPlus.Mem.IA.ClightPlusMemIAproofStore
public import ClightPlus.Mem.IA.ClightPlusMemIAproofSubptr
public import ClightPlus.Mem.IA.ClightPlusMemIAproofCmpptr
public import ClightPlus.Mem.IA.ClightPlusMemIAproofNonnull
public import ClightPlus.Mem.IA.ClightPlusMemIAproofMemcpy
public import ClightPlus.Mem.IA.ClightPlusMemIAproofGetvalidptr
public import ClightPlus.Mem.IA.ClightPlusMemIAproofMalloc
public import ClightPlus.Mem.IA.ClightPlusMemIAproofFree
public import ClightPlus.Mem.IA.ClightPlusMemIAproofCapture
public import ClightPlus.Mem.ClightPlusMemRAGlobal
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # ClightPlus memory simulation

Lean port of `mem/ClightPlusMemIAproof.v`.
-/

namespace ClightPlus

open CRIS itreeS
open Iris BI Iris.Discrete Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open Ctypes Clight
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.iris.style.nameCheck false
attribute [local simp] Iris.Discrete.CMRA.unit_left_id Iris.Discrete.CMRA.unit_right_id
  Iris.Option.op_none_left_id Iris.Option.op_none_right_id
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

local instance instDecidablePltIA (x y : Pos) : Decidable (Plt x y) :=
  inferInstanceAs (Decidable (x.toNat < y.toNat))

@[rocq_alias _start_wf]
theorem _start_wf :
    (∀ (b : block) (ofs : _root_.Int), 0 ≤ ofs →
      sim_cnt ((Iris.Discrete.CMRA.unit : __pointstoRA) b ofs)
        (PMap.get b Mem.empty.mem_access ofs)
        (ZMap.get ofs (PMap.get b Mem.empty.mem_contents))) ∧
    ∀ b : block,
      sim_allocated ((Iris.Discrete.CMRA.unit : __allocatedRA) b)
        (((Iris.Discrete.CMRA.unit : _blocksizeRA) (some b)) •
          if Plt b Pos.P1 then Iris.Discrete.CMRA.unit else some Pending)
        (PMap.get b Mem.empty.mem_access)
        (PMap.get b Mem.empty.mem_contents) := by
  constructor
  · intro b ofs _
    simp only [Mem.empty, PMap.gi]
    exact sim_cnt.sim_empty _ _ _ rfl
  · intro b
    exact sim_allocated.sim_allocated_empty _ _ _ _ rfl

private theorem pos_of_succ_nat_toNat (n : Nat) :
    (Pos.of_succ_nat n).toNat = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Pos.of_succ_nat, Pos.ofNat, Pos.succ_toNat, ih]

private theorem mem_alloc_nextblock (m : mem) (lo hi : _root_.Int)
    (m' : mem) (b : block) (ALLOC : Mem.alloc m lo hi = (m', b)) :
    m'.nextblock = m.nextblock.succ := by
  have H := congrArg (fun x => x.1.nextblock) ALLOC
  symm
  simpa [Mem.alloc] using H

private theorem alloc_globals_nextblock_toNat (genv : GEnv.t.{0})
    (l : GEnv.t.{0}) (mem m : ClightPlus.mem)
    (ALLOC : MemI.alloc_globals genv mem l = some m) :
    m.nextblock.toNat = mem.nextblock.toNat + l.length := by
  induction l generalizing mem m with
  | nil =>
      simp only [MemI.alloc_globals, Option.some.injEq] at ALLOC
      subst m
      simp
  | cons hd l ih =>
      rcases hd with ⟨id, t⟩
      simp only [MemI.alloc_globals] at ALLOC
      cases DOWN : Any.downcast
          (T := globdef Clight.fundef Ctypes.type) t with
      | none =>
          simp only [DOWN] at ALLOC
          rcases HALLOC : Mem.alloc mem 0 0 with ⟨mem1, b⟩
          rw [HALLOC] at ALLOC
          have Htail := ih mem1 m ALLOC
          have Hnext := mem_alloc_nextblock mem 0 0 mem1 b HALLOC
          rw [Hnext, Pos.succ_toNat] at Htail
          simpa only [List.length_cons] using (show
            m.nextblock.toNat = mem.nextblock.toNat + (l.length + 1) by omega)
      | some gd =>
          simp only [DOWN] at ALLOC
          cases HGLOBAL : MemI.alloc_global genv mem gd with
          | none => simp [HGLOBAL] at ALLOC
          | some mem1 =>
              simp only [HGLOBAL] at ALLOC
              have Htail := ih mem1 m ALLOC
              have Hnext := alloc_gl_nextblock genv mem gd mem1 HGLOBAL
              rw [Hnext, Pos.succ_toNat] at Htail
              simpa only [List.length_cons] using (show
                m.nextblock.toNat = mem.nextblock.toNat + (l.length + 1) by omega)

@[rocq_alias init_len]
theorem init_len (sk : GEnv.t.{0}) (m : mem)
    (MEMWF : MemI.load_mem sk = some m) :
    Pos.of_succ_nat sk.length = m.nextblock := by
  unfold MemI.load_mem at MEMWF
  have H := alloc_globals_nextblock_toNat sk sk Mem.empty m MEMWF
  apply Pos.Pos_toNat_inj
  rw [pos_of_succ_nat_toNat]
  simpa [Mem.empty, Nat.add_comm] using! H.symm

def initSizeTailAt (nextblock : block) : _blocksizeRA := fun ob =>
  match ob with
  | some b => if Plt b nextblock then Iris.Discrete.CMRA.unit else some Pending
  | none => some (Shot (0 : _root_.Int))

def initAddressIA : _blockaddressRA := fun ob =>
  match ob with
  | some _ => some Pending
  | none => some (Shot Ptrofs.zero)

private def pendingSizeIA (b : block) : _blocksizeRA := fun ob =>
  match ob with
  | some b' => if b' = b then some Pending else Iris.Discrete.CMRA.unit
  | none => Iris.Discrete.CMRA.unit

def initMemResource (p : __pointstoRA) (a : __allocatedRA)
    (s : _blocksizeRA) (nextblock : block) : memUR :=
  (((Iris.Discrete.Auth.auth (Iris.Discrete.DFrac.own (1 : Iris.Discrete.PNat)) p,
      Iris.Discrete.Auth.auth (Iris.Discrete.DFrac.own (1 : Iris.Discrete.PNat)) a),
    s • initSizeTailAt nextblock),
  initAddressIA)

private theorem sim_cnt_nextblock_unit
    {res : Option (DFracAgree.DFracAgreeR Iris.Std.Qp memvalO)}
    {perm : perm_kind → Option permission} {mv : memval}
    (SIM : sim_cnt res perm mv) (NONE : perm Cur = none) :
    res = Iris.Discrete.CMRA.unit := by
  cases SIM with
  | sim_empty => assumption
  | sim_cnt_readable => simp_all

private theorem sim_allocated_pending_unit
    {res : Option (DFracAgree.DFracAgreeR Iris.Std.Qp tagO)}
    {perm : _root_.Int → perm_kind → Option permission}
    {cnt : ZMap.t memval}
    (SIM : sim_allocated res
      (some (Pending : oneshotR _root_.Int)) perm cnt) :
    res = Iris.Discrete.CMRA.unit := by
  cases SIM with
  | sim_allocated_empty => assumption
  | sim_allocated_nonempty => simp [Pending, Shot] at *

private theorem qp_half_le_one_ia : ((1 : Iris.Std.Qp) / 2) ≤ Q1 := by
  unfold Q1
  exact Iris.Std.Qp.div_le 1 2
    ((Iris.Std.pos_to_Qp_inj_le Pos.xH (Pos.xH~0)).mp (by decide))

private theorem alloc_fun_unmodified (sk : GEnv.t.{0})
    (mem : ClightPlus.mem) (f : Clight.fundef) (mem1 : ClightPlus.mem)
    (b : block) (ALLOC : MemI.alloc_global sk mem (Gfun f) = some mem1)
    (DIF : b ≠ mem.nextblock) :
    PMap.get b mem1.mem_access = PMap.get b mem.mem_access ∧
      PMap.get b mem1.mem_contents = PMap.get b mem.mem_contents := by
  simp only [MemI.alloc_global] at ALLOC
  rcases HALLOC : Mem.alloc mem 0 1 with ⟨m0, b0⟩
  rw [HALLOC] at ALLOC
  have HB : b0 = mem.nextblock := by
    simpa [Mem.alloc] using congrArg Prod.snd HALLOC |>.symm
  unfold Mem.drop_perm at ALLOC
  split at ALLOC
  next HP =>
    simp only [Option.some.injEq] at ALLOC
    subst mem1
    have DIF0 : b ≠ b0 := by simpa [HB] using DIF
    have HM := congrArg Prod.fst HALLOC
    simp only [Mem.alloc] at HM
    subst m0
    constructor
    · unfold Mem.dropPermMem Mem.dropAccessMap
      rw [PMap.gso b b0 _ _ DIF0]
      unfold Mem.allocAccessMap
      rw [PMap.gso b mem.nextblock _ _ DIF]
    · unfold Mem.dropPermMem Mem.allocContents
      rw [PMap.gso b mem.nextblock _ _ DIF]
  next HP => contradiction

private theorem alloc_fun_modified_access (sk : GEnv.t.{0})
    (mem : ClightPlus.mem) (f : Clight.fundef) (mem1 : ClightPlus.mem)
    (ALLOC : MemI.alloc_global sk mem (Gfun f) = some mem1) :
    (∀ ofs, 0 ≤ ofs ∧ ofs < 1 →
      PMap.get mem.nextblock mem1.mem_access ofs Cur = some Nonempty) ∧
    (∀ ofs, ¬(0 ≤ ofs ∧ ofs < 1) →
      PMap.get mem.nextblock mem1.mem_access ofs Cur = none) := by
  simp only [MemI.alloc_global] at ALLOC
  rcases HALLOC : Mem.alloc mem 0 1 with ⟨m0, b0⟩
  rw [HALLOC] at ALLOC
  have HB : b0 = mem.nextblock := by
    simpa [Mem.alloc] using congrArg Prod.snd HALLOC |>.symm
  unfold Mem.drop_perm at ALLOC
  split at ALLOC
  next HP =>
    simp only [Option.some.injEq] at ALLOC
    subst mem1
    rw [← HB]
    constructor
    · intro ofs RAN
      unfold Mem.dropPermMem Mem.dropAccessMap
      rw [PMap.gss]
      simp [Mem.dropAccessAt, Mem.inInterval, RAN]
    · intro ofs RAN
      unfold Mem.dropPermMem Mem.dropAccessMap
      rw [PMap.gss]
      simp only [Mem.dropAccessAt]
      rw [if_neg (by simpa [Mem.inInterval] using RAN)]
      have HM := congrArg Prod.fst HALLOC
      simp only [Mem.alloc] at HM
      subst m0
      unfold Mem.allocAccessMap
      rw [HB]
      rw [PMap.gss]
      simp [Mem.allocAccess, RAN]
  next HP => contradiction

private theorem alloc_fun_modified_content (sk : GEnv.t.{0})
    (mem : ClightPlus.mem) (f : Clight.fundef) (mem1 : ClightPlus.mem)
    (ALLOC : MemI.alloc_global sk mem (Gfun f) = some mem1) :
    PMap.get mem.nextblock mem1.mem_contents = ZMap.init memval.Undef := by
  simp only [MemI.alloc_global] at ALLOC
  rcases HALLOC : Mem.alloc mem 0 1 with ⟨m0, b0⟩
  rw [HALLOC] at ALLOC
  have HB : b0 = mem.nextblock := by
    simpa [Mem.alloc] using congrArg Prod.snd HALLOC |>.symm
  unfold Mem.drop_perm at ALLOC
  split at ALLOC
  next HP =>
    simp only [Option.some.injEq] at ALLOC
    subst mem1
    have HM := congrArg Prod.fst HALLOC
    simp only [Mem.alloc] at HM
    subst m0
    unfold Mem.dropPermMem Mem.allocContents
    rw [PMap.gss]
  next HP => contradiction

private theorem store_init_data_outside_ia (sk : GEnv.t.{0})
    (c1 c2 : __pointstoRA) (b : block) (i ofs : _root_.Int)
    (o : Option Iris.Std.Qp) (id : init_data)
    (STORE : MemA.store_init_data sk c1 b i o id = some c2)
    (OUT : ¬(i ≤ ofs ∧ ofs < i + init_data_size id))
    (BASE : c1 b ofs = Iris.Discrete.CMRA.unit) : c2 b ofs = Iris.Discrete.CMRA.unit := by
  have UNCHANGED (EQ : c2 = c1) : c2 b ofs = Iris.Discrete.CMRA.unit := by
    subst c2
    exact BASE
  have POINTS (mvs : List memval) (q : Iris.Std.Qp)
      (HLEN : _root_.Int.ofNat mvs.length = init_data_size id)
      (EQ : c2 = __points_to b i mvs q • c1) :
      c2 b ofs = Iris.Discrete.CMRA.unit := by
    subst c2
    change __points_to b i mvs q b ofs • c1 b ofs = Iris.Discrete.CMRA.unit
    have OUT' : ¬(i ≤ ofs ∧ ofs < i + _root_.Int.ofNat mvs.length) := by
      rw [HLEN]
      exact OUT
    rw [points_to_outbound b i mvs q ofs OUT', BASE,
      Iris.Discrete.CMRA.unit_left_id]
  cases id with
  | Init_int8 n =>
      by_cases H : align_chunk Mint8unsigned ∣ i
      · cases o with
        | none =>
            simp only [MemA.store_init_data, H, ↓reduceIte,
              Option.some.injEq] at STORE
            exact UNCHANGED STORE.symm
        | some q =>
            simp only [MemA.store_init_data, H, ↓reduceIte,
              Option.some.injEq] at STORE
            exact POINTS _ q (by
              simp [encode_val_length, size_chunk_nat, size_chunk,
                init_data_size]) STORE.symm
      · simp [MemA.store_init_data, H] at STORE
  | Init_int16 n =>
      by_cases H : align_chunk Mint16unsigned ∣ i
      · cases o with
        | none =>
            simp only [MemA.store_init_data, H, ↓reduceIte,
              Option.some.injEq] at STORE
            exact UNCHANGED STORE.symm
        | some q =>
            simp only [MemA.store_init_data, H, ↓reduceIte,
              Option.some.injEq] at STORE
            exact POINTS _ q (by
              simp [encode_val_length, size_chunk_nat, size_chunk,
                init_data_size]) STORE.symm
      · simp [MemA.store_init_data, H] at STORE
  | Init_int32 n =>
      by_cases H : align_chunk Mint32 ∣ i
      · cases o with
        | none =>
            simp only [MemA.store_init_data, H, ↓reduceIte,
              Option.some.injEq] at STORE
            exact UNCHANGED STORE.symm
        | some q =>
            simp only [MemA.store_init_data, H, ↓reduceIte,
              Option.some.injEq] at STORE
            exact POINTS _ q (by
              simp [encode_val_length, size_chunk_nat, size_chunk,
                init_data_size]) STORE.symm
      · simp [MemA.store_init_data, H] at STORE
  | Init_int64 n =>
      by_cases H : align_chunk Mint64 ∣ i
      · cases o with
        | none =>
            simp only [MemA.store_init_data, H, ↓reduceIte,
              Option.some.injEq] at STORE
            exact UNCHANGED STORE.symm
        | some q =>
            simp only [MemA.store_init_data, H, ↓reduceIte,
              Option.some.injEq] at STORE
            exact POINTS _ q (by
              simp [encode_val_length, size_chunk_nat, size_chunk,
                init_data_size]) STORE.symm
      · simp [MemA.store_init_data, H] at STORE
  | Init_float32 n =>
      by_cases H : align_chunk Mfloat32 ∣ i
      · cases o with
        | none =>
            simp only [MemA.store_init_data, H, ↓reduceIte,
              Option.some.injEq] at STORE
            exact UNCHANGED STORE.symm
        | some q =>
            simp only [MemA.store_init_data, H, ↓reduceIte,
              Option.some.injEq] at STORE
            exact POINTS _ q (by
              simp [encode_val_length, size_chunk_nat, size_chunk,
                init_data_size]) STORE.symm
      · simp [MemA.store_init_data, H] at STORE
  | Init_float64 n =>
      by_cases H : align_chunk Mfloat64 ∣ i
      · cases o with
        | none =>
            simp only [MemA.store_init_data, H, ↓reduceIte,
              Option.some.injEq] at STORE
            exact UNCHANGED STORE.symm
        | some q =>
            simp only [MemA.store_init_data, H, ↓reduceIte,
              Option.some.injEq] at STORE
            exact POINTS _ q (by
              simp [encode_val_length, size_chunk_nat, size_chunk,
                init_data_size]) STORE.symm
      · simp [MemA.store_init_data, H] at STORE
  | Init_space z =>
      cases o with
      | none =>
          simp only [MemA.store_init_data, Option.some.injEq] at STORE
          exact UNCHANGED STORE.symm
      | some q =>
          simp only [MemA.store_init_data, Option.some.injEq] at STORE
          exact POINTS _ q (by
            simp [init_data_size, Int.ofNat_eq_natCast]) STORE.symm
  | Init_addrof symb z =>
      cases HFIND : (CEnv.load_genvenv sk).id2blk
          (Clightdefs.string_of_ident symb) with
      | none => simp [MemA.store_init_data, HFIND] at STORE
      | some b' =>
          by_cases H : align_chunk Mptr ∣ i
          · cases o with
            | none =>
                simp only [MemA.store_init_data, HFIND, H, ↓reduceIte,
                  Option.some.injEq] at STORE
                exact UNCHANGED STORE.symm
            | some q =>
                simp only [MemA.store_init_data, HFIND, H, ↓reduceIte,
                  Option.some.injEq] at STORE
                exact POINTS _ q (by
                  simp [encode_val_length, size_chunk_nat, size_chunk,
                    init_data_size, Mptr, Archi.ptr64]) STORE.symm
          · simp [MemA.store_init_data, HFIND, H] at STORE

private theorem store_init_data_list_outside_ia (sk : GEnv.t.{0})
    (b : block) (l : List init_data) (u : __pointstoRA)
    (o : Option Iris.Std.Qp)
    (STORE : MemA.store_init_data_list sk (Iris.Discrete.CMRA.unit : __pointstoRA)
      b 0 o l = some u) (ofs : _root_.Int)
    (OUT : ¬(0 ≤ ofs ∧ ofs < init_data_list_size l)) :
    u b ofs = Iris.Discrete.CMRA.unit := by
  have AUX : ∀ (l' : List init_data) (i : _root_.Int)
      (c1 c2 : __pointstoRA),
      MemA.store_init_data_list sk c1 b i o l' = some c2 →
      0 ≤ i → i + init_data_list_size l' ≤ init_data_list_size l →
      c1 b ofs = Iris.Discrete.CMRA.unit → c2 b ofs = Iris.Discrete.CMRA.unit := by
    intro l'
    induction l' with
    | nil =>
        intro i c1 c2 HS _ _ HBASE
        simp only [MemA.store_init_data_list, Option.some.injEq] at HS
        subst c2
        exact HBASE
    | cons id l' ih =>
        intro i c1 c2 HS HI HBOUND HBASE
        simp only [MemA.store_init_data_list] at HS
        cases HHEAD : MemA.store_init_data sk c1 b i o id with
        | none => simp [HHEAD] at HS
        | some c =>
            simp only [HHEAD, Option.bind_some] at HS
            have HHEADSIZE := init_data_size_pos id
            have HTAILSIZE := init_data_list_size_pos l'
            have HOUTHEAD : ¬(i ≤ ofs ∧ ofs < i + init_data_size id) := by
              intro HR
              apply OUT
              constructor
              · omega
              · simp only [init_data_list_size] at HBOUND
                omega
            have HBASE' := store_init_data_outside_ia sk c1 c b i ofs o id
              HHEAD HOUTHEAD HBASE
            apply ih (i + init_data_size id) c c2 HS
            · omega
            · simpa only [init_data_list_size, add_assoc] using HBOUND
            · exact HBASE'
  apply AUX l 0 (Iris.Discrete.CMRA.unit : __pointstoRA) u STORE
  · omega
  · omega
  · rfl

private theorem stored_init_sim_cnt_ia (sk : GEnv.t.{0})
    (mem mem1 : ClightPlus.mem) (v : globvar Ctypes.type)
    (pi u : __pointstoRA) (q : Iris.Std.Qp) (ofs : _root_.Int)
    (STORE : MemA.store_init_data_list sk (Iris.Discrete.CMRA.unit : __pointstoRA)
      mem.nextblock 0 (some q) v.gvar_init = some u)
    (ALLOC : MemI.alloc_global sk mem (Gvar v) = some mem1)
    (PUNIT : pi mem.nextblock ofs = Iris.Discrete.CMRA.unit)
    (RANGE : 0 ≤ ofs ∧ ofs < init_data_list_size v.gvar_init)
    (QWF : q ≤ Q1)
    (PREAD : perm_order (Genv.perm_globvar v) Readable)
    (QWRITE : q = Q1 → perm_order (Genv.perm_globvar v) Writable) :
    sim_cnt ((pi • u) mem.nextblock ofs)
      (PMap.get mem.nextblock mem1.mem_access ofs)
      (ZMap.get ofs (PMap.get mem.nextblock mem1.mem_contents)) := by
  obtain ⟨mvl, BYTE, CONTENT⟩ :=
    store_init_data_list_content sk mem.nextblock q v.gvar_init u STORE
  have HLEN := decode_init_len sk v.gvar_init mvl BYTE
  have HSZ : 0 < init_data_list_size v.gvar_init := by omega
  have HIDX : ofs.toNat < mvl.length := by
    rw [HLEN]
    exact (Int.toNat_lt_toNat HSZ).2 RANGE.2
  let mv : memval := mvl[ofs.toNat]
  have FIND : mvl[ofs.toNat]? = some mv :=
    List.getElem?_eq_getElem HIDX
  have SRC := CONTENT ofs mv RANGE.1 FIND
  have TGT := alloc_gl_modified_content sk mem v mem1 ofs.toNat mv mvl
    ALLOC BYTE FIND
  have HOFS : _root_.Int.ofNat ofs.toNat = ofs :=
    Int.toNat_of_nonneg RANGE.1
  rw [HOFS] at TGT
  apply sim_cnt.sim_cnt_readable (q := q)
      (p := Genv.perm_globvar v)
  · rw [TGT, discreteFunLookupOp, discreteFunLookupOp, PUNIT,
      Iris.Discrete.CMRA.unit_left_id]
    exact SRC
  · exact QWF
  · exact (alloc_gl_modified_access sk mem v mem1 ALLOC).1 ofs RANGE
  · exact PREAD
  · exact QWRITE

private theorem init_wf_pure_aux (sk l : GEnv.t.{0})
    (m mem : ClightPlus.mem)
    (pi : __pointstoRA) (ai : __allocatedRA) (si : _blocksizeRA)
    (p : __pointstoRA) (a : __allocatedRA) (s : _blocksizeRA)
    (RESWF : MemA.alloc_globals sk (pi, ai, si) mem.nextblock l =
      some (p, a, s))
    (MEMWF : MemI.alloc_globals sk mem l = some m)
    (INV_CNT : ∀ b ofs, 0 ≤ ofs →
      sim_cnt (pi b ofs) (PMap.get b mem.mem_access ofs)
        (ZMap.get ofs (PMap.get b mem.mem_contents)))
    (INV_ALLOC : ∀ b,
      sim_allocated (ai b)
        (si (some b) •
          if Plt b mem.nextblock then Iris.Discrete.CMRA.unit else some Pending)
        (PMap.get b mem.mem_access) (PMap.get b mem.mem_contents))
    (CONC_EMPTY : mem.mem_concrete = PTree.empty _root_.Int)
    (SRES_NONE : si none = Iris.Discrete.CMRA.unit)
    (SRES_NEXT : ∀ b, Ple mem.nextblock b →
      si (some b) = Iris.Discrete.CMRA.unit)
    (SRES_NOUNIT : ∀ b, Plt b mem.nextblock →
      si (some b) ≠ Iris.Discrete.CMRA.unit)
    (SIM_CA : ∀ b ofs q mv, pi b ofs = some (q, mv) →
      ∃ q' tg, ai b = some (q', tg)) :
    sim_mem (initMemResource p a s m.nextblock) m := by
  induction l generalizing m mem pi ai si p a s with
  | nil =>
      simp only [MemA.alloc_globals, Option.some.injEq] at RESWF
      simp only [MemI.alloc_globals, Option.some.injEq] at MEMWF
      rcases RESWF with ⟨rfl, rfl, rfl⟩
      subst m
      apply sim_mem.sim_mem_intro
      · exact INV_CNT
      · intro ob
        cases ob with
        | none => rfl
        | some b =>
            simp only
            rw [CONC_EMPTY, PTree.gempty]
            apply sim_concrete.sim_logical
            unfold initAddressIA
            rfl
      · intro ob
        cases ob with
        | none =>
            simp only
            unfold initSizeTailAt
            rw [discreteFunLookupOp, SRES_NONE, Iris.Discrete.CMRA.unit_left_id]
        | some b =>
            simp only
            constructor
            · simpa only [initSizeTailAt] using! INV_ALLOC b
            · constructor
              · intro Hle
                unfold initSizeTailAt
                rw [discreteFunLookupOp]
                have Hnlt : ¬Plt b mem.nextblock := by
                  intro Hlt
                  simp only [Plt] at Hlt
                  simp only [Ple] at Hle
                  omega
                simp only [Hnlt, ↓reduceIte, SRES_NEXT b Hle,
                  Iris.Discrete.CMRA.unit_left_id]
              · unfold initSizeTailAt
                rw [discreteFunLookupOp]
                by_cases Hlt : Plt b mem.nextblock
                · simp only [Hlt, ↓reduceIte, Iris.Discrete.CMRA.unit_right_id]
                  exact SRES_NOUNIT b Hlt
                · simp only [Hlt, ↓reduceIte]
                  cases hsi : si (some b) with
                  | none => simp [hsi]
                  | some val =>
                      intro H
                      cases H
      · intro b ofs q mv sz _ HP _
        exact SIM_CA b ofs q mv HP
  | cons hd l ih =>
      rcases hd with ⟨name, raw⟩
      simp only [MemA.alloc_globals] at RESWF
      simp only [MemI.alloc_globals] at MEMWF
      cases DOWN : Any.downcast
          (T := globdef Clight.fundef Ctypes.type) raw with
      | none =>
          simp only [DOWN] at RESWF MEMWF
          let mem1 := (Mem.alloc mem 0 0).1
          change MemI.alloc_globals sk mem1 l = some m at MEMWF
          apply ih m mem1 pi ai (si • pendingSizeIA mem.nextblock) p a s
          · simpa only [pendingSizeIA, mem1, Mem.alloc] using! RESWF
          · exact MEMWF
          · intro b ofs HOFS
            by_cases EQ : b = mem.nextblock
            · subst b
              have OLD := INV_CNT mem.nextblock ofs HOFS
              have NONE := mem.nextblock_noaccess mem.nextblock ofs Cur
                (Plt_strict mem.nextblock)
              exact sim_cnt.sim_empty _ _ _
                (sim_cnt_nextblock_unit OLD NONE)
            · simp only [mem1, Mem.alloc, Mem.allocAccessMap,
                Mem.allocContents]
              rw [PMap.gso b mem.nextblock _ _ EQ,
                PMap.gso b mem.nextblock _ _ EQ]
              exact INV_CNT b ofs HOFS
          · intro b
            by_cases EQ : b = mem.nextblock
            · subst b
              have OLD := INV_ALLOC mem.nextblock
              have Hnlt := Plt_strict mem.nextblock
              have Hle := Ple_refl mem.nextblock
              simp only [Hnlt, ↓reduceIte, SRES_NEXT mem.nextblock Hle,
                Iris.Discrete.CMRA.unit_left_id] at OLD
              exact sim_allocated.sim_allocated_empty _ _ _ _
                (sim_allocated_pending_unit OLD)
            · have Hlt : Plt b mem.nextblock.succ ↔
                  Plt b mem.nextblock := by
                have EQnat : b.toNat ≠ mem.nextblock.toNat := by
                  intro H
                  exact EQ (Pos.Pos_toNat_inj H)
                simp only [Plt, Pos.succ_toNat]
                omega
              simp only [mem1, Mem.alloc, Mem.allocAccessMap,
                Mem.allocContents, discreteFunLookupOp]
              rw [PMap.gso b mem.nextblock _ _ EQ,
                PMap.gso b mem.nextblock _ _ EQ]
              have HPEND : pendingSizeIA mem.nextblock (some b) =
                  Iris.Discrete.CMRA.unit := by simp [pendingSizeIA, EQ]
              rw [HPEND, Iris.Discrete.CMRA.unit_right_id]
              simp only [Hlt]
              exact INV_ALLOC b
          · simpa only [mem1, Mem.alloc] using CONC_EMPTY
          · rw [discreteFunLookupOp, SRES_NONE]
            rfl
          · intro b Hle
            have HleOld : Ple mem.nextblock b :=
              Ple_trans mem.nextblock mem.nextblock.succ b
                (Ple_succ mem.nextblock) (by
                  simpa only [mem1, Mem.alloc] using Hle)
            have Hne : b ≠ mem.nextblock := by
              intro EQ
              subst b
              have := Hle
              simp only [mem1, Mem.alloc, Ple, Pos.succ_toNat] at this
              omega
            rw [discreteFunLookupOp, SRES_NEXT b HleOld]
            have HPEND : pendingSizeIA mem.nextblock (some b) =
                Iris.Discrete.CMRA.unit := by
              unfold pendingSizeIA
              simp only
              exact if_neg Hne
            rw [HPEND, Iris.Discrete.CMRA.unit_left_id]
          · intro b Hlt
            by_cases EQ : b = mem.nextblock
            · subst b
              rw [discreteFunLookupOp,
                SRES_NEXT mem.nextblock (Ple_refl mem.nextblock)]
              simp [pendingSizeIA]
            · have HltOld : Plt b mem.nextblock := by
                simp only [mem1, Mem.alloc, Plt, Pos.succ_toNat] at Hlt
                have EQnat : b.toNat ≠ mem.nextblock.toNat := by
                  intro H
                  exact EQ (Pos.Pos_toNat_inj H)
                simp only [Plt]
                omega
              rw [discreteFunLookupOp]
              have HPEND : pendingSizeIA mem.nextblock (some b) =
                  Iris.Discrete.CMRA.unit := by
                unfold pendingSizeIA
                simp only
                exact if_neg EQ
              rw [HPEND, Iris.Discrete.CMRA.unit_right_id]
              exact SRES_NOUNIT b HltOld
          · exact SIM_CA
      | some gd =>
          simp only [DOWN] at RESWF MEMWF
          cases SRC : MemA.alloc_global sk (pi, ai, si) mem.nextblock gd with
          | none => simp [SRC] at RESWF
          | some srcRes =>
              rcases srcRes with ⟨pi1, ai1, si1⟩
              simp only [SRC] at RESWF
              cases TGT : MemI.alloc_global sk mem gd with
              | none => simp [TGT] at MEMWF
              | some mem1 =>
                  simp only [TGT] at MEMWF
                  have HNEXT := alloc_gl_nextblock sk mem gd mem1 TGT
                  have HCONC := alloc_gl_concrete sk mem gd mem1 TGT
                  have RESWF' : MemA.alloc_globals sk (pi1, ai1, si1)
                      mem1.nextblock l = some (p, a, s) := by
                    rw [HNEXT]
                    exact RESWF
                  cases gd with
                  | Gfun f =>
                      simp only [MemA.alloc_global, Option.some.injEq] at SRC
                      rcases SRC with ⟨rfl, rfl, rfl⟩
                      apply ih m mem1 pi
                        (ai • __allocated_with mem.nextblock Unfreeable
                          ((1 : Iris.Std.Qp) / 2))
                        (si • __has_size (some mem.nextblock) 1) p a s
                        RESWF' MEMWF
                      · intro b ofs HOFS
                        by_cases EQ : b = mem.nextblock
                        · subst b
                          have OLD := INV_CNT mem.nextblock ofs HOFS
                          have NONE := mem.nextblock_noaccess
                            mem.nextblock ofs Cur (Plt_strict mem.nextblock)
                          exact sim_cnt.sim_empty _ _ _
                            (sim_cnt_nextblock_unit OLD NONE)
                        · obtain ⟨HACC, HCNT⟩ :=
                            alloc_fun_unmodified sk mem f mem1 b TGT EQ
                          rw [HACC, HCNT]
                          exact INV_CNT b ofs HOFS
                      · intro b
                        rw [HNEXT]
                        by_cases EQ : b = mem.nextblock
                        · subst b
                          have OLD := INV_ALLOC mem.nextblock
                          have AUNIT : ai mem.nextblock = Iris.Discrete.CMRA.unit := by
                            apply sim_allocated_pending_unit
                            simpa only [Plt_strict, ↓reduceIte,
                              SRES_NEXT mem.nextblock
                                (Ple_refl mem.nextblock),
                              Iris.Discrete.CMRA.unit_left_id] using OLD
                          have HACCESS :=
                            (alloc_fun_modified_access sk mem f mem1 TGT).1
                          apply sim_allocated.sim_allocated_nonempty
                              (q := ((1 : Iris.Std.Qp) / 2))
                              (tag := Unfreeable) (sz := 1)
                              (init := 0) (minp := Nonempty)
                          · simp [discreteFunLookupOp, __allocated_with,
                              AUNIT]
                          · simp [discreteFunLookupOp, __has_size,
                              SRES_NEXT mem.nextblock
                                (Ple_refl mem.nextblock), Plt]
                            rw [if_pos (by
                              simp [Plt, Pos.succ_toNat]),
                              Iris.Discrete.CMRA.unit_right_id]
                          · intro H
                            cases H
                          · intro _
                            rfl
                          · exact qp_half_le_one_ia
                          · intro _
                            rfl
                          · intro H
                            have Hlt : ((1 : Iris.Std.Qp) / 2) < 1 :=
                              Iris.Std.Qp.div_lt 1 2
                                ((Iris.Std.pos_to_Qp_inj_lt
                                  Pos.xH (Pos.xH~0)).mp (by decide))
                            rw [H] at Hlt
                            exact (Iris.Std.Qp.lt_strict.irreflexivity 1 Hlt).elim
                          · intro ofs RAN
                            refine ⟨Nonempty, HACCESS ofs RAN,
                              perm_refl Nonempty⟩
                          · intro ofs RAN
                            exact (alloc_fun_modified_access sk mem f mem1
                              TGT).2 ofs RAN
                        · have HLT : Plt b mem.nextblock.succ ↔
                              Plt b mem.nextblock := by
                            have EQnat : b.toNat ≠ mem.nextblock.toNat := by
                              intro H
                              exact EQ (Pos.Pos_toNat_inj H)
                            simp only [Plt, Pos.succ_toNat]
                            omega
                          obtain ⟨HACC, HCNT⟩ :=
                            alloc_fun_unmodified sk mem f mem1 b TGT EQ
                          have HAUNIT : __allocated_with mem.nextblock
                              Unfreeable ((1 : Iris.Std.Qp) / 2) b = Iris.Discrete.CMRA.unit := by
                            unfold __allocated_with
                            rw [if_neg EQ]
                            rfl
                          have HSUNIT : __has_size (some mem.nextblock) 1
                              (some b) = Iris.Discrete.CMRA.unit := by
                            change (if b = mem.nextblock then
                              some (Shot 1) else none) = none
                            exact if_neg EQ
                          rw [discreteFunLookupOp, HAUNIT,
                            Iris.Discrete.CMRA.unit_right_id, discreteFunLookupOp,
                            HSUNIT, Iris.Discrete.CMRA.unit_right_id, HACC, HCNT]
                          by_cases HB : Plt b mem.nextblock
                          · have HB' : Plt b mem.nextblock.succ := HLT.mpr HB
                            rw [if_pos HB']
                            simpa only [if_pos HB] using INV_ALLOC b
                          · have HB' : ¬Plt b mem.nextblock.succ := by
                              intro H
                              exact HB (HLT.mp H)
                            rw [if_neg HB']
                            simpa only [if_neg HB] using INV_ALLOC b
                      · exact HCONC.trans CONC_EMPTY
                      · rw [discreteFunLookupOp, SRES_NONE]
                        have HUNIT : __has_size (some mem.nextblock) 1 none =
                            Iris.Discrete.CMRA.unit := rfl
                        rw [HUNIT, Iris.Discrete.CMRA.unit_left_id]
                      · intro b HLE
                        rw [HNEXT] at HLE
                        have HLE' : Ple mem.nextblock b :=
                          Ple_trans mem.nextblock mem.nextblock.succ b
                            (Ple_succ mem.nextblock) HLE
                        have HNE : b ≠ mem.nextblock := by
                          intro EQ
                          subst b
                          simp only [Ple, Pos.succ_toNat] at HLE
                          omega
                        rw [discreteFunLookupOp, SRES_NEXT b HLE']
                        have HUNIT : __has_size (some mem.nextblock) 1
                            (some b) = Iris.Discrete.CMRA.unit := by
                          change (if b = mem.nextblock then
                            some (Shot 1) else none) = none
                          exact if_neg HNE
                        rw [HUNIT, Iris.Discrete.CMRA.unit_left_id]
                      · intro b HLT
                        rw [HNEXT] at HLT
                        by_cases EQ : b = mem.nextblock
                        · subst b
                          simp [discreteFunLookupOp, __has_size,
                            SRES_NEXT mem.nextblock
                              (Ple_refl mem.nextblock), Shot]
                        · have HLT' : Plt b mem.nextblock := by
                            simp only [Plt, Pos.succ_toNat] at HLT ⊢
                            have EQnat : b.toNat ≠ mem.nextblock.toNat := by
                              intro H
                              exact EQ (Pos.Pos_toNat_inj H)
                            omega
                          rw [discreteFunLookupOp]
                          have HUNIT : __has_size
                              (some mem.nextblock) 1 (some b) = Iris.Discrete.CMRA.unit := by
                            change (if b = mem.nextblock then
                              some (Shot 1) else none) = none
                            exact if_neg EQ
                          rw [HUNIT, Iris.Discrete.CMRA.unit_right_id]
                          exact SRES_NOUNIT b HLT'
                      · intro b ofs q mv HP
                        obtain ⟨q', tg, HA⟩ := SIM_CA b ofs q mv HP
                        by_cases EQ : b = mem.nextblock
                        · subst b
                          have OLD := INV_ALLOC mem.nextblock
                          have AUNIT : ai mem.nextblock = Iris.Discrete.CMRA.unit := by
                            apply sim_allocated_pending_unit
                            simpa only [Plt_strict, ↓reduceIte,
                              SRES_NEXT mem.nextblock
                                (Ple_refl mem.nextblock),
                              Iris.Discrete.CMRA.unit_left_id] using OLD
                          rw [AUNIT] at HA
                          contradiction
                        · refine ⟨q', tg, ?_⟩
                          simp [discreteFunLookupOp, __allocated_with,
                            EQ, HA]
                  | Gvar v =>
                      simp only [MemA.alloc_global] at SRC
                      let oq : Option Iris.Std.Qp :=
                        match Genv.perm_globvar v with
                        | Freeable | Writable => some 1
                        | Readable => some ((1 : Iris.Std.Qp) / 2)
                        | Nonempty => none
                      change (match MemA.store_init_data_list sk
                          (Iris.Discrete.CMRA.unit : __pointstoRA) mem.nextblock 0 oq
                          v.gvar_init with
                        | some u => some
                            (pi • u,
                              ai • __allocated_with mem.nextblock
                                Unfreeable ((1 : Iris.Std.Qp) / 2),
                              si • __has_size (some mem.nextblock)
                                (init_data_list_size v.gvar_init))
                        | none => none) = some (pi1, ai1, si1) at SRC
                      cases STORE : MemA.store_init_data_list sk
                          (Iris.Discrete.CMRA.unit : __pointstoRA) mem.nextblock 0 oq
                          v.gvar_init with
                      | none => simp [STORE] at SRC
                      | some u =>
                          simp only [STORE, Option.some.injEq] at SRC
                          rcases SRC with ⟨rfl, rfl, rfl⟩
                          apply ih m mem1 (pi • u)
                            (ai • __allocated_with mem.nextblock Unfreeable
                              ((1 : Iris.Std.Qp) / 2))
                            (si • __has_size (some mem.nextblock)
                              (init_data_list_size v.gvar_init)) p a s
                            RESWF' MEMWF
                          · intro b ofs HOFS
                            by_cases EQ : b = mem.nextblock
                            · subst b
                              have OLD := INV_CNT mem.nextblock ofs HOFS
                              have NONE := mem.nextblock_noaccess
                                mem.nextblock ofs Cur
                                  (Plt_strict mem.nextblock)
                              have PUNIT := sim_cnt_nextblock_unit OLD NONE
                              by_cases RANGE : 0 ≤ ofs ∧
                                  ofs < init_data_list_size v.gvar_init
                              · cases HPERM : Genv.perm_globvar v with
                                | Freeable =>
                                    have STORE' : MemA.store_init_data_list sk
                                        (Iris.Discrete.CMRA.unit : __pointstoRA)
                                        mem.nextblock 0 (some 1)
                                        v.gvar_init = some u := by
                                      simpa [oq, HPERM] using STORE
                                    exact stored_init_sim_cnt_ia sk mem mem1 v
                                      pi u 1 ofs STORE' TGT PUNIT RANGE
                                      (by simp [Q1])
                                      (by simpa [HPERM] using
                                        (perm_F_any Readable))
                                      (fun _ => by simpa [HPERM] using
                                        (perm_F_any Writable))
                                | Writable =>
                                    have STORE' : MemA.store_init_data_list sk
                                        (Iris.Discrete.CMRA.unit : __pointstoRA)
                                        mem.nextblock 0 (some 1)
                                        v.gvar_init = some u := by
                                      simpa [oq, HPERM] using STORE
                                    exact stored_init_sim_cnt_ia sk mem mem1 v
                                      pi u 1 ofs STORE' TGT PUNIT RANGE
                                      (by simp [Q1])
                                      (by simpa [HPERM] using perm_W_R)
                                      (fun _ => by simpa [HPERM] using
                                        (perm_refl Writable))
                                | Readable =>
                                    have STORE' : MemA.store_init_data_list sk
                                        (Iris.Discrete.CMRA.unit : __pointstoRA)
                                        mem.nextblock 0 (some ((1 : Iris.Std.Qp) / 2))
                                        v.gvar_init = some u := by
                                      simpa [oq, HPERM] using STORE
                                    exact stored_init_sim_cnt_ia sk mem mem1 v
                                      pi u ((1 : Iris.Std.Qp) / 2) ofs STORE' TGT
                                      PUNIT RANGE qp_half_le_one_ia
                                      (by simpa [HPERM] using
                                        (perm_refl Readable)) (by
                                        intro H
                                        have Hlt : ((1 : Iris.Std.Qp) / 2) < 1 :=
                                          Iris.Std.Qp.div_lt 1 2
                                            ((Iris.Std.pos_to_Qp_inj_lt
                                              Pos.xH (Pos.xH~0)).mp
                                              (by decide))
                                        rw [H] at Hlt
                                        exact (Iris.Std.Qp.lt_strict.irreflexivity
                                          1 Hlt).elim)
                                | Nonempty =>
                                    have STORE' : MemA.store_init_data_list sk
                                        (Iris.Discrete.CMRA.unit : __pointstoRA)
                                        mem.nextblock 0 none v.gvar_init =
                                          some u := by
                                      simpa [oq, HPERM] using STORE
                                    have UEQ := store_init_data_list_nonempty
                                      sk mem.nextblock 0 v.gvar_init
                                      (Iris.Discrete.CMRA.unit : __pointstoRA) u STORE'
                                    apply sim_cnt.sim_empty
                                    rw [discreteFunLookupOp,
                                      discreteFunLookupOp, PUNIT]
                                    have UUNIT : u mem.nextblock ofs =
                                        Iris.Discrete.CMRA.unit := by
                                      rw [← UEQ]
                                      rfl
                                    rw [UUNIT, Iris.Discrete.CMRA.unit_left_id]
                              · have UUNIT :=
                                  store_init_data_list_outside_ia sk
                                    mem.nextblock v.gvar_init u oq STORE ofs
                                    RANGE
                                apply sim_cnt.sim_empty
                                rw [discreteFunLookupOp,
                                  discreteFunLookupOp, PUNIT, UUNIT,
                                  Iris.Discrete.CMRA.unit_left_id]
                            · obtain ⟨HACC, HCNT⟩ := alloc_gl_unmodified
                                sk mem v mem1 b TGT EQ
                              have UUNIT : u b ofs = Iris.Discrete.CMRA.unit := by
                                have H := store_init_data_list_diff_blk sk
                                  mem.nextblock b 0 v.gvar_init
                                  (Iris.Discrete.CMRA.unit : __pointstoRA) u oq
                                  (Ne.symm EQ) STORE ofs
                                simpa using! H.symm
                              rw [HACC, HCNT, discreteFunLookupOp,
                                discreteFunLookupOp, UUNIT,
                                Iris.Discrete.CMRA.unit_right_id]
                              exact INV_CNT b ofs HOFS
                          · intro b
                            rw [HNEXT]
                            by_cases EQ : b = mem.nextblock
                            · subst b
                              have OLD := INV_ALLOC mem.nextblock
                              have AUNIT : ai mem.nextblock = Iris.Discrete.CMRA.unit := by
                                apply sim_allocated_pending_unit
                                simpa only [Plt_strict, ↓reduceIte,
                                  SRES_NEXT mem.nextblock
                                    (Ple_refl mem.nextblock),
                                  Iris.Discrete.CMRA.unit_left_id] using OLD
                              have HACCESS :=
                                (alloc_gl_modified_access sk mem v mem1 TGT).1
                              apply sim_allocated.sim_allocated_nonempty
                                  (q := ((1 : Iris.Std.Qp) / 2))
                                  (tag := Unfreeable)
                                  (sz := init_data_list_size v.gvar_init)
                                  (init := 0) (minp := Nonempty)
                              · simp [discreteFunLookupOp,
                                  __allocated_with, AUNIT]
                              · simp [discreteFunLookupOp, __has_size,
                                  SRES_NEXT mem.nextblock
                                    (Ple_refl mem.nextblock), Plt]
                                rw [if_pos (by
                                  simp [Plt, Pos.succ_toNat]),
                                  Iris.Discrete.CMRA.unit_right_id]
                              · intro H
                                cases H
                              · intro _
                                rfl
                              · exact qp_half_le_one_ia
                              · intro _
                                rfl
                              · intro H
                                have Hlt : ((1 : Iris.Std.Qp) / 2) < 1 :=
                                  Iris.Std.Qp.div_lt 1 2
                                    ((Iris.Std.pos_to_Qp_inj_lt
                                      Pos.xH (Pos.xH~0)).mp (by decide))
                                rw [H] at Hlt
                                exact (Iris.Std.Qp.lt_strict.irreflexivity 1 Hlt).elim
                              · intro ofs RAN
                                refine ⟨Genv.perm_globvar v,
                                  HACCESS ofs RAN, perm_any_N _⟩
                              · intro ofs RAN
                                exact (alloc_gl_modified_access sk mem v mem1
                                  TGT).2 ofs RAN
                            · have HLT : Plt b mem.nextblock.succ ↔
                                  Plt b mem.nextblock := by
                                have EQnat : b.toNat ≠
                                    mem.nextblock.toNat := by
                                  intro H
                                  exact EQ (Pos.Pos_toNat_inj H)
                                simp only [Plt, Pos.succ_toNat]
                                omega
                              obtain ⟨HACC, HCNT⟩ := alloc_gl_unmodified
                                sk mem v mem1 b TGT EQ
                              have HAUNIT : __allocated_with mem.nextblock
                                  Unfreeable ((1 : Iris.Std.Qp) / 2) b =
                                    Iris.Discrete.CMRA.unit :=
                                allocated_with_diff_blk mem.nextblock b
                                  Unfreeable ((1 : Iris.Std.Qp) / 2) (Ne.symm EQ)
                              have HSUNIT : __has_size
                                  (some mem.nextblock)
                                  (init_data_list_size v.gvar_init)
                                  (some b) = Iris.Discrete.CMRA.unit := by
                                change (if b = mem.nextblock then
                                  some (Shot
                                    (init_data_list_size v.gvar_init))
                                  else none) = none
                                exact if_neg EQ
                              rw [discreteFunLookupOp, HAUNIT,
                                Iris.Discrete.CMRA.unit_right_id, discreteFunLookupOp,
                                HSUNIT, Iris.Discrete.CMRA.unit_right_id, HACC, HCNT]
                              by_cases HB : Plt b mem.nextblock
                              · have HB' : Plt b mem.nextblock.succ :=
                                  HLT.mpr HB
                                rw [if_pos HB']
                                simpa only [if_pos HB] using INV_ALLOC b
                              · have HB' : ¬Plt b mem.nextblock.succ := by
                                  intro H
                                  exact HB (HLT.mp H)
                                rw [if_neg HB']
                                simpa only [if_neg HB] using INV_ALLOC b
                          · exact HCONC.trans CONC_EMPTY
                          · rw [discreteFunLookupOp, SRES_NONE]
                            have HUNIT : __has_size (some mem.nextblock)
                                (init_data_list_size v.gvar_init) none =
                                  Iris.Discrete.CMRA.unit := rfl
                            rw [HUNIT, Iris.Discrete.CMRA.unit_left_id]
                          · intro b HLE
                            rw [HNEXT] at HLE
                            have HLE' : Ple mem.nextblock b :=
                              Ple_trans mem.nextblock mem.nextblock.succ b
                                (Ple_succ mem.nextblock) HLE
                            have HNE : b ≠ mem.nextblock := by
                              intro EQ
                              subst b
                              simp only [Ple, Pos.succ_toNat] at HLE
                              omega
                            rw [discreteFunLookupOp, SRES_NEXT b HLE']
                            have HUNIT : __has_size (some mem.nextblock)
                                (init_data_list_size v.gvar_init) (some b) =
                                  Iris.Discrete.CMRA.unit := by
                              change (if b = mem.nextblock then
                                some (Shot
                                  (init_data_list_size v.gvar_init))
                                else none) = none
                              exact if_neg HNE
                            rw [HUNIT, Iris.Discrete.CMRA.unit_left_id]
                          · intro b HLT
                            rw [HNEXT] at HLT
                            by_cases EQ : b = mem.nextblock
                            · subst b
                              simp [discreteFunLookupOp, __has_size,
                                SRES_NEXT mem.nextblock
                                  (Ple_refl mem.nextblock), Shot]
                            · have HLT' : Plt b mem.nextblock := by
                                simp only [Plt, Pos.succ_toNat] at HLT ⊢
                                have EQnat : b.toNat ≠
                                    mem.nextblock.toNat := by
                                  intro H
                                  exact EQ (Pos.Pos_toNat_inj H)
                                omega
                              rw [discreteFunLookupOp]
                              have HUNIT : __has_size (some mem.nextblock)
                                  (init_data_list_size v.gvar_init)
                                  (some b) = Iris.Discrete.CMRA.unit := by
                                change (if b = mem.nextblock then
                                  some (Shot
                                    (init_data_list_size v.gvar_init))
                                  else none) = none
                                exact if_neg EQ
                              rw [HUNIT, Iris.Discrete.CMRA.unit_right_id]
                              exact SRES_NOUNIT b HLT'
                          · intro b ofs q mv HP
                            by_cases EQ : b = mem.nextblock
                            · subst b
                              have OLD := INV_ALLOC mem.nextblock
                              have AUNIT : ai mem.nextblock = Iris.Discrete.CMRA.unit := by
                                apply sim_allocated_pending_unit
                                simpa only [Plt_strict, ↓reduceIte,
                                  SRES_NEXT mem.nextblock
                                    (Ple_refl mem.nextblock),
                                  Iris.Discrete.CMRA.unit_left_id] using OLD
                              refine ⟨Iris.Discrete.DFrac.own ((1 : Iris.Std.Qp) / 2),
                                Agree.toAgree Unfreeable, ?_⟩
                              rw [discreteFunLookupOp, AUNIT,
                                Iris.Discrete.CMRA.unit_left_id]
                              unfold __allocated_with
                              rw [if_pos rfl]
                              rfl
                            · have UUNIT : u b ofs = Iris.Discrete.CMRA.unit := by
                                have H := store_init_data_list_diff_blk sk
                                  mem.nextblock b 0 v.gvar_init
                                  (Iris.Discrete.CMRA.unit : __pointstoRA) u oq
                                  (Ne.symm EQ) STORE ofs
                                simpa using! H.symm
                              rw [discreteFunLookupOp,
                                discreteFunLookupOp, UUNIT,
                                Iris.Discrete.CMRA.unit_right_id] at HP
                              obtain ⟨q', tg, HA⟩ :=
                                SIM_CA b ofs q mv HP
                              refine ⟨q', tg, ?_⟩
                              rw [discreteFunLookupOp,
                                allocated_with_diff_blk mem.nextblock b
                                  Unfreeable ((1 : Iris.Std.Qp) / 2) (Ne.symm EQ),
                                Iris.Discrete.CMRA.unit_right_id]
                              exact HA

@[rocq_alias init_wf]
theorem init_wf (sk : GEnv.t.{0}) (m : mem)
    (p : __pointstoRA) (a : __allocatedRA) (s : _blocksizeRA)
    (RESWF : MemA.alloc_globals sk
      ((Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit) :
        __pointstoRA × __allocatedRA × _blocksizeRA)
      Pos.P1 sk = some (p, a, s))
    (MEMWF : MemI.load_mem sk = some m) :
    ⊢@{iProp «Σ»} iprop(
      own (clightmemGS.clightmem_name «Σ»)
        (ULift.up
          ((((● p, ● a),
              s • ((fun ob : Option block =>
                match ob with
                | some b =>
                    if Plt b (Pos.of_succ_nat sk.length)
                    then Iris.Discrete.CMRA.unit else some Pending
                | none => some (Shot (0 : _root_.Int))) : _blocksizeRA)),
            (fun ob : Option block =>
              match ob with
              | some _ => some Pending
              | none => some (Shot Ptrofs.zero))) : memUR) :
          ClightMemRA) -∗
      ∃ mem_tgt : mem, ∃ mem_src : memUR,
        ⌜Any.upcast m = Any.upcast mem_tgt ∧ sim_mem mem_src mem_tgt⌝ ∗
        own (clightmemGS.clightmem_name «Σ»)
          (ULift.up mem_src : ClightMemRA)) := by
  have HSTART := _start_wf
  have MEMWF' : MemI.alloc_globals sk Mem.empty sk = some m := by
    simpa only [MemI.load_mem] using MEMWF
  have HSIM : sim_mem (initMemResource p a s m.nextblock) m := by
    apply init_wf_pure_aux sk sk m Mem.empty
      (Iris.Discrete.CMRA.unit : __pointstoRA) (Iris.Discrete.CMRA.unit : __allocatedRA)
      (Iris.Discrete.CMRA.unit : _blocksizeRA) p a s RESWF MEMWF'
      HSTART.1 HSTART.2
    · rfl
    · rfl
    · intro b _
      rfl
    · intro b HLT
      have HPOS := Pos.Pos_toNat_pos b
      simp only [Mem.empty, Plt] at HLT
      change b.toNat < 1 at HLT
      omega
    · intro b ofs q mv H
      simp at H
  have HLEN := init_len sk m MEMWF
  iintro A
  iexists m
  iexists initMemResource p a s m.nextblock
  isplitr [A]
  · ipure_intro
    exact ⟨rfl, HSIM⟩
  · ieval (rewrite [HLEN]) in A
    ieval (change (own (clightmemGS.clightmem_name «Σ») (ULift.up (initMemResource p a s m.nextblock) : ClightMemRA) : iProp «Σ») ⊢ _) in A
    iexact A

private theorem initSizeTailAt_null_dup (nextblock : block) :
    initSizeTailAt nextblock • __has_size none 0 =
      initSizeTailAt nextblock := by
  funext ob
  rw [discreteFunLookupOp]
  cases ob with
  | none =>
      simp only [initSizeTailAt, __has_size]
      change some (Shot (0 : _root_.Int)) •
          some (Shot (0 : _root_.Int)) =
        some (Shot (0 : _root_.Int))
      rw [← OptionCMRA.some_op]
      congr 1
      unfold Shot
      change Csum.op (Csum.inr (Agree.toAgree (0 : _root_.Int)))
        (Csum.inr (Agree.toAgree (0 : _root_.Int))) =
          Csum.inr (Agree.toAgree (0 : _root_.Int))
      rw [← Csum.inr_op, Agree.agree_idemp]
  | some b => simp [initSizeTailAt, __has_size]

private theorem initAddressIA_null_dup :
    initAddressIA • __has_base none Ptrofs.zero = initAddressIA := by
  funext ob
  rw [discreteFunLookupOp]
  cases ob with
  | none =>
      simp only [initAddressIA, __has_base]
      change some (Shot Ptrofs.zero) • some (Shot Ptrofs.zero) =
        some (Shot Ptrofs.zero)
      rw [← OptionCMRA.some_op]
      congr 1
      unfold Shot
      change Csum.op (Csum.inr (Agree.toAgree Ptrofs.zero))
        (Csum.inr (Agree.toAgree Ptrofs.zero)) =
          Csum.inr (Agree.toAgree Ptrofs.zero)
      rw [← Csum.inr_op, Agree.agree_idemp]
  | some b => simp [initAddressIA, __has_base]

theorem initMemResource_null_split (p : __pointstoRA)
    (a : __allocatedRA) (s : _blocksizeRA) (nextblock : block) :
    initMemResource p a s nextblock =
      (initMemResource p a s nextblock •
        _has_base none Ptrofs.zero) • _has_size none 0 := by
  unfold initMemResource _has_base _has_size
  change
    (((Iris.Discrete.Auth.auth (Iris.Discrete.DFrac.own (1 : Iris.Discrete.PNat)) p,
          Iris.Discrete.Auth.auth (Iris.Discrete.DFrac.own (1 : Iris.Discrete.PNat)) a),
        s • initSizeTailAt nextblock), initAddressIA) =
      (((
          (Iris.Discrete.Auth.auth (Iris.Discrete.DFrac.own (1 : Iris.Discrete.PNat)) p •
              (Iris.Discrete.CMRA.unit : _pointstoRA)) • Iris.Discrete.CMRA.unit,
          (Iris.Discrete.Auth.auth (Iris.Discrete.DFrac.own (1 : Iris.Discrete.PNat)) a •
              (Iris.Discrete.CMRA.unit : _allocatedRA)) • Iris.Discrete.CMRA.unit),
        ((s • initSizeTailAt nextblock) • Iris.Discrete.CMRA.unit) •
          __has_size none 0),
       (initAddressIA • __has_base none Ptrofs.zero) • Iris.Discrete.CMRA.unit)
  simp only [Iris.Discrete.CMRA.unit_right_id]
  rw [← Iris.Discrete.CMRA.assoc, initSizeTailAt_null_dup, initAddressIA_null_dup]

def failedSizeIA : _blocksizeRA := fun ob =>
  match ob with
  | some _ => some Pending
  | none => some (Shot (0 : _root_.Int))

def failedMemResource : memUR :=
  (((Iris.Discrete.Auth.auth (Iris.Discrete.DFrac.own (1 : Iris.Discrete.PNat))
        (Iris.Discrete.CMRA.unit : __pointstoRA),
      Iris.Discrete.Auth.auth (Iris.Discrete.DFrac.own (1 : Iris.Discrete.PNat))
        (Iris.Discrete.CMRA.unit : __allocatedRA)),
    failedSizeIA),
  initAddressIA)

private theorem failedSizeIA_null_dup :
    failedSizeIA • __has_size none 0 = failedSizeIA := by
  funext ob
  rw [discreteFunLookupOp]
  cases ob with
  | none =>
      simp only [failedSizeIA, __has_size]
      change some (Shot (0 : _root_.Int)) •
          some (Shot (0 : _root_.Int)) =
        some (Shot (0 : _root_.Int))
      rw [← OptionCMRA.some_op]
      congr 1
      unfold Shot
      change Csum.op (Csum.inr (Agree.toAgree (0 : _root_.Int)))
        (Csum.inr (Agree.toAgree (0 : _root_.Int))) =
          Csum.inr (Agree.toAgree (0 : _root_.Int))
      rw [← Csum.inr_op, Agree.agree_idemp]
  | some b => simp [failedSizeIA, __has_size]

theorem failedMemResource_null_split :
    failedMemResource =
      (failedMemResource • _has_base none Ptrofs.zero) •
        _has_size none 0 := by
  unfold failedMemResource _has_base _has_size
  change
    (((Iris.Discrete.Auth.auth (Iris.Discrete.DFrac.own (1 : Iris.Discrete.PNat))
          (Iris.Discrete.CMRA.unit : __pointstoRA),
        Iris.Discrete.Auth.auth (Iris.Discrete.DFrac.own (1 : Iris.Discrete.PNat))
          (Iris.Discrete.CMRA.unit : __allocatedRA)), failedSizeIA), initAddressIA) =
      (((
          (Iris.Discrete.Auth.auth (Iris.Discrete.DFrac.own (1 : Iris.Discrete.PNat))
              (Iris.Discrete.CMRA.unit : __pointstoRA) • Iris.Discrete.CMRA.unit) • Iris.Discrete.CMRA.unit,
          (Iris.Discrete.Auth.auth (Iris.Discrete.DFrac.own (1 : Iris.Discrete.PNat))
              (Iris.Discrete.CMRA.unit : __allocatedRA) • Iris.Discrete.CMRA.unit) • Iris.Discrete.CMRA.unit),
        (failedSizeIA • Iris.Discrete.CMRA.unit) • __has_size none 0),
       (initAddressIA • __has_base none Ptrofs.zero) • Iris.Discrete.CMRA.unit)
  simp only [Iris.Discrete.CMRA.unit_right_id]
  rw [failedSizeIA_null_dup, initAddressIA_null_dup]

theorem res_init_success (genv : GEnv.t.{0})
    (p : __pointstoRA) (a : __allocatedRA) (s : _blocksizeRA)
    (H : MemA.alloc_globals genv
      ((Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit) :
        __pointstoRA × __allocatedRA × _blocksizeRA)
      Pos.P1 genv = some (p, a, s)) :
    MemA.res_init genv =
      initMemResource p a s (Pos.of_succ_nat genv.length) := by
  unfold MemA.res_init
  rw [H]
  unfold initMemResource initSizeTailAt initAddressIA Plt
  rfl

theorem res_init_failure (genv : GEnv.t.{0})
    (H : MemA.alloc_globals genv
      ((Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit) :
        __pointstoRA × __allocatedRA × _blocksizeRA)
      Pos.P1 genv = none) :
    MemA.res_init genv = failedMemResource := by
  unfold MemA.res_init
  rw [H]
  rfl

theorem failed_mem_sim (genv : GEnv.t.{0}) :
    sim_mem failedMemResource (MemI.default_mem genv) := by
  unfold failedMemResource
  apply sim_mem.sim_mem_intro
  · intro b ofs _
    exact sim_cnt.sim_empty _ _ _ rfl
  · intro ob
    cases ob with
    | none => rfl
    | some b =>
        simp only [initAddressIA, MemI.default_mem]
        rw [show Mem.empty.mem_concrete = PTree.empty _ by rfl,
          PTree.gempty]
        exact sim_concrete.sim_logical _ rfl
  · intro ob
    cases ob with
    | none => rfl
    | some b =>
        refine ⟨sim_allocated.sim_allocated_empty _ _ _ _ rfl, ?_, ?_⟩
        · intro _
          rfl
        · simp [failedSizeIA]
  · intro b ofs q mv sz _ H _
    simp at H

omit [clightmemGS «Σ»] in
theorem fname_ofList_map_Forall
    (P : fname → Option (fnsem_type.{0} «Σ») → Prop)
    (l : List (fname × Option (fnsem_type.{0} «Σ»)))
    (ALL : ∀ k v, (k, v) ∈ l → P k v) :
    FinMap.map_Forall P
      (PartialMap.ofList l : fnsemmap.{0} «Σ») := by
  intro k v Hlookup
  induction l generalizing k v with
  | nil =>
      change PartialMap.get? (∅ : fnsemmap.{0} «Σ») k = some v at Hlookup
      rw [Iris.Std.lookup_empty] at Hlookup
      contradiction
  | cons hd l ih =>
      rcases hd with ⟨i, x⟩
      rw [Iris.Std.LawfulPartialMap.ofList_cons,
        Iris.Std.lookup_insert_Some] at Hlookup
      rcases Hlookup with ⟨Hik, Hx⟩ | ⟨_, Htail⟩
      · subst k
        subst v
        exact ALL i x (by simp)
      · apply ih
        · intro k' v' Hin
          exact ALL k' v' (by simp [Hin])
        · exact Htail

theorem fname_mem_dom_ofList_iff {V : Type v}
    (l : List (fname × V)) (fn : fname) :
    fn ∈ FinMapDom.dom
        (PartialMap.ofList l : GMap fname V) ↔
      fn ∈ l.map Prod.fst := by
  change (PartialMap.get?
    (PartialMap.ofList l : GMap fname V) fn).isSome = true ↔
      fn ∈ l.map Prod.fst
  induction l with
  | nil =>
      rw [show (PartialMap.ofList [] : GMap fname V) = ∅ by rfl,
        Iris.Std.lookup_empty]
      simp
  | cons hd l ih =>
      rcases hd with ⟨i, x⟩
      rw [Iris.Std.LawfulPartialMap.ofList_cons]
      by_cases H : i = fn
      · subst fn
        rw [Iris.Std.lookup_insert]
        simp
      · have H' : fn ≠ i := Ne.symm H
        rw [Iris.Std.lookup_insert_ne H]
        simp [H, H', ih]

variable (genv : GEnv.t.{0})

namespace ClightPlusMemIAproof

@[rocq_alias ClightPlusMemIAproof.Ist]
def Ist (STATE : stateGS «Σ») : iProp «Σ» :=
  iprop(∃ mem_tgt : Mem.mem, ∃ mem_src : memUR,
    (MemI.v_mem ↦tgt (((mem_tgt : Mem.mem)↑) : Any.t.{0})) ∗
    ⌜sim_mem mem_src mem_tgt⌝ ∗
    own (clightmemGS.clightmem_name «Σ») (ULift.up mem_src : ClightMemRA) ∗
    ((uninit ((1 : Iris.Std.Qp) / 2) ∗
        genv_permissions_uncaptured genv genv Pos.P1 ∗
        (Vnullptr ≃[m_null] Vnullptr)) ∨ init))

end ClightPlusMemIAproof

variable (SpMem : specmap.{0} «Σ»)

set_option maxHeartbeats 2000000 in
@[rocq_alias correct_mod]
theorem correct_mod :
    MemA.InitCond genv ⊢@{iProp «Σ»}
      ISim.t (Γ := Γ) (β := β) contextuality.open
        (MemA.t (Γ := Γ) (β := β) (τ := τ) genv SpMem)
        (MemI.t (Γ := Γ) (β := β) (τ := τ) genv)
        (ClightPlusMemIAproof.Ist genv) := by
  iintro INIT
  iunfold ISim.t
  isplitl [INIT]
  · iunfold ISim.init_ist
    iintro %Hwf
    isplitl []
    · ipure_intro
      exact List.Subperm.refl _
    · iintro %STATE SRC TGT
      ihave ⟨%ov, ⟨%Hmem, ⟨MEM, _⟩⟩⟩ :=
        state_init_tgt_acc _ _ MemI.v_mem (by
          simp [MemI.t, SMod.to_mod, Mod.scopes, SMod.scopes,
            MemI.Mod, MemI.v_mem, MemI.scopes, sf]) $$ TGT
      simp [MemI.t, SMod.to_mod, Mod.initial_st, SMod.initial_st,
        MemI.Mod, MemI.initial_st, MemI.v_mem,
        Iris.Std.lookup_singleton] at Hmem
      iunfold MemA.InitCond in INIT
      icases INIT with ⟨U, A, G⟩
      cases HLOAD : MemI.load_mem genv with
      | some m =>
          simp only [HLOAD] at Hmem
          subst ov
          cases HALLOC : MemA.alloc_globals genv
              ((Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit) :
                __pointstoRA × __allocatedRA × _blocksizeRA)
              Pos.P1 genv with
          | none =>
              have HFAIL := (init_fail_iff genv).mp HALLOC
              rw [HLOAD] at HFAIL
              contradiction
          | some res =>
              rcases res with ⟨p, a, s⟩
              have HRES := res_init_success genv p a s HALLOC
              ieval (rewrite [HRES]) in A
              ieval (rewrite [initMemResource_null_split p a s
                (Pos.of_succ_nat genv.length)]) in A
              ieval (rewrite [show
                (ULift.up
                  ((initMemResource p a s (Pos.of_succ_nat genv.length) •
                      _has_base none Ptrofs.zero) • _has_size none 0) :
                    ClightMemRA) =
                  (ULift.up
                    (initMemResource p a s (Pos.of_succ_nat genv.length) •
                      _has_base none Ptrofs.zero) : ClightMemRA) •
                    ULift.up (_has_size none 0) by rfl,
                own_op]) in A
              icases A with ⟨A, #Y⟩
              ieval (rewrite [show
                (ULift.up
                  (initMemResource p a s (Pos.of_succ_nat genv.length) •
                    _has_base none Ptrofs.zero) : ClightMemRA) =
                  (ULift.up
                    (initMemResource p a s (Pos.of_succ_nat genv.length)) :
                      ClightMemRA) •
                    ULift.up (_has_base none Ptrofs.zero) by rfl,
                own_op]) in A
              icases A with ⟨A, #X⟩
              have INIT := init_wf («Σ» := «Σ») genv m p a s HALLOC HLOAD
              change ⊢@{iProp «Σ»} iprop(own (clightmemGS.clightmem_name «Σ»)
                (ULift.up (initMemResource p a s (Pos.of_succ_nat genv.length)) : ClightMemRA) -∗
                ∃ mem_tgt : mem, ∃ mem_src : memUR,
                  ⌜Any.upcast m = Any.upcast mem_tgt ∧ sim_mem mem_src mem_tgt⌝ ∗
                  own (clightmemGS.clightmem_name «Σ») (ULift.up mem_src : ClightMemRA)) at INIT
              ihave IW := INIT $$ A
              icases IW with ⟨%mem_tgt, %mem_src, %HM, A⟩
              rcases HM with ⟨HEQ, HSIM⟩
              ieval (rewrite [HEQ]) in MEM
              iunfold ClightPlusMemIAproof.Ist
              iexists mem_tgt
              iexists mem_src
              isplitl [MEM]
              · iexact MEM
              isplitl []
              · ipure_intro
                exact HSIM
              isplitl [A]
              · iexact A
              · ileft
                isplitl [U]
                · iexact U
                isplitl [G]
                · iexact G
                · iapply has_base_size_equiv_null
                  · iexact Y
                  · iexact X
      | none =>
          simp only [HLOAD] at Hmem
          subst ov
          cases HALLOC : MemA.alloc_globals genv
              ((Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit) :
                __pointstoRA × __allocatedRA × _blocksizeRA)
              Pos.P1 genv with
          | some res =>
              have HFAIL := (init_fail_iff genv).mpr HLOAD
              rw [HALLOC] at HFAIL
              contradiction
          | none =>
              have HRES := res_init_failure genv HALLOC
              ieval (rewrite [HRES]) in A
              ieval (rewrite [failedMemResource_null_split,
                show
                  (ULift.up
                    ((failedMemResource • _has_base none Ptrofs.zero) •
                      _has_size none 0) : ClightMemRA) =
                    (ULift.up
                      (failedMemResource • _has_base none Ptrofs.zero) :
                        ClightMemRA) • ULift.up (_has_size none 0) by rfl,
                own_op]) in A
              icases A with ⟨A, #Y⟩
              ieval (rewrite [show
                (ULift.up
                  (failedMemResource • _has_base none Ptrofs.zero) :
                    ClightMemRA) =
                  (ULift.up failedMemResource : ClightMemRA) •
                    ULift.up (_has_base none Ptrofs.zero) by rfl,
                own_op]) in A
              icases A with ⟨A, #X⟩
              iunfold ClightPlusMemIAproof.Ist
              iexists MemI.default_mem genv
              iexists failedMemResource
              isplitl [MEM]
              · iexact MEM
              isplitl []
              · ipure_intro
                exact failed_mem_sim genv
              isplitl [A]
              · iexact A
              · ileft
                isplitl [U]
                · iexact U
                isplitl [G]
                · iexact G
                · iapply has_base_size_equiv_null
                  · iexact Y
                  · iexact X
  · iunfold ISim.sim_funs
    iintro %Hwf
    isplitl []
    · ipure_intro
      constructor
      · unfold MemA.t SMod.to_mod Mod.fnsems SMod.fnsems
        rw [cStart_map_Forall_extTreeMap_map]
        unfold MemA.Mod MemA.fnsems_mema
        dsimp only
        apply fname_ofList_map_Forall
        intro k v H
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at H
        rcases H with H | H | H | H | H | H | H | H | H | H | H | H | H
        all_goals
          injection H with Hk Hv
          subst k
          subst v
          rfl
      · intro fn Hfn
        unfold MemA.t at Hfn
        unfold MemI.t
        rw [cStart_dom_to_mod] at Hfn ⊢
        change fn ∈ FinMapDom.dom (MemA.fnsems_mema genv) at Hfn
        change fn ∈ FinMapDom.dom (MemI.fnsems genv)
        unfold MemA.fnsems_mema at Hfn
        unfold MemI.fnsems
        rw [fname_mem_dom_ofList_iff] at Hfn ⊢
        simpa only [List.map_cons, List.map_nil] using Hfn
    · iintro %fn %Hfn
      unfold MemA.t at Hfn
      rw [cStart_dom_to_mod] at Hfn
      change fn ∈ FinMapDom.dom (MemA.fnsems_mema genv) at Hfn
      unfold MemA.fnsems_mema at Hfn
      rw [fname_mem_dom_ofList_iff] at Hfn
      simp only [List.map_cons, List.map_nil, Prod.fst,
        List.mem_cons, List.not_mem_nil, _root_.or_false] at Hfn
      rcases Hfn with Hfn | Hfn | Hfn | Hfn | Hfn | Hfn | Hfn |
        Hfn | Hfn | Hfn | Hfn | Hfn | Hfn
      · subst fn
        exact ClightPlusMemIAproof_capture.simF_init_mem (Γ := Γ) (β := β) (τ := τ) (genv := genv) (SpMem := SpMem)
      · subst fn
        exact ClightPlusMemIAproof_salloc.simF_salloc (Γ := Γ) (β := β) (τ := τ) (genv := genv) (SpMem := SpMem)
      · subst fn
        exact ClightPlusMemIAproof_sfree.simF_sfree (Γ := Γ) (β := β) (τ := τ) (genv := genv) (SpMem := SpMem)
      · subst fn
        exact ClightPlusMemIAproof_load.simF_load (Γ := Γ) (β := β) (τ := τ) (genv := genv) (SpMem := SpMem)
      · subst fn
        exact ClightPlusMemIAproof_store.simF_store (Γ := Γ) (β := β) (τ := τ) (genv := genv) (SpMem := SpMem)
      · subst fn
        exact ClightPlusMemIAproof_subptr.simF_sub_ptr (Γ := Γ) (β := β) (τ := τ) (genv := genv) (SpMem := SpMem)
      · subst fn
        exact ClightPlusMemIAproof_cmpptr.simF_cmp_ptr (Γ := Γ) (β := β) (τ := τ) (genv := genv) (SpMem := SpMem)
      · subst fn
        exact ClightPlusMemIAproof_getvalidptr.simF_get_valid_ptr (Γ := Γ) (β := β) (τ := τ) (genv := genv) (SpMem := SpMem)
      · subst fn
        exact ClightPlusMemIAproof_nonnull.simF_non_null (Γ := Γ) (β := β) (τ := τ) (genv := genv) (SpMem := SpMem)
      · subst fn
        exact ClightPlusMemIAproof_malloc.simF_malloc (Γ := Γ) (β := β) (τ := τ) (genv := genv) (SpMem := SpMem)
      · subst fn
        exact ClightPlusMemIAproof_free.simF_free (Γ := Γ) (β := β) (τ := τ) (genv := genv) (SpMem := SpMem)
      · subst fn
        exact ClightPlusMemIAproof_memcpy.simF_memcpy (Γ := Γ) (β := β) (τ := τ) (genv := genv) (SpMem := SpMem)
      · subst fn
        exact ClightPlusMemIAproof_capture.simF_capture (Γ := Γ) (β := β) (τ := τ) (genv := genv) (SpMem := SpMem)

end

end ClightPlus
