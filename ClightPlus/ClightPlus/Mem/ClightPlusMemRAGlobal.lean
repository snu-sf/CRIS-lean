/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.CompilerProof.ClightPlusInitProof
public import ClightPlus.Mem.IA.ClightPlusMemIAproofHeader
public import ClightPlus.Mem.ClightPlusMemI
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Initial global-memory resources

Lean port of `mem/ClightPlusMemRAGlobal.v`.
-/

namespace ClightPlus

open CRIS itreeS
open Iris BI Iris.Discrete Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open Ctypes Clight
open scoped itreeS.ITreeNotations

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.iris.style.nameCheck false
set_option backward.isDefEq.respectTransparency.types false

attribute [local simp] Iris.Discrete.CMRA.unit_left_id Iris.Discrete.CMRA.unit_right_id

noncomputable section

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [clightmemGS «Σ»]

private theorem pos_toNat_ofNat (n : Nat) :
    (Pos.ofNat n).toNat = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Pos.ofNat, Pos.succ_toNat, ih]

private theorem pos_of_nat_toNat (p : Pos) : Pos.of_nat p.toNat = p := by
  apply Pos.Pos_toNat_inj
  cases h : p.toNat with
  | zero => exact ((Pos.Pos_toNat_pos p).ne' h).elim
  | succ n =>
      simp only [Pos.of_nat]
      exact pos_toNat_ofNat n

private theorem pos_of_nat_cons_offset (p : Pos) (n : Nat) :
    Pos.of_nat (p.toNat + (n + 1)) =
      Pos.of_nat (p.succ.toNat + n) := by
  congr 1
  rw [Pos.succ_toNat]
  omega

local instance instDecidablePlt (x y : Pos) : Decidable (Plt x y) :=
  inferInstanceAs (Decidable (x.toNat < y.toNat))

private theorem add_points_fresh_valid (res : __pointstoRA) (b : block)
    (p : _root_.Int) (mvs : List memval) (q : Iris.Std.Qp)
    (V : ✓ res) (Q : q ≤ 1)
    (FRESH : ∀ ofs, p ≤ ofs → res b ofs = Iris.Discrete.CMRA.unit) :
    ✓ (__points_to b p mvs q • res) ∧
      ∀ ofs, p + _root_.Int.ofNat mvs.length ≤ ofs →
        (__points_to b p mvs q • res) b ofs = Iris.Discrete.CMRA.unit := by
  constructor
  · rw [Iris.Discrete.CMRA.comm]
    exact points_to_wf res b p mvs q V Q fun ofs RANGE =>
      FRESH ofs RANGE.1
  · intro ofs RANGE
    have Hlen : 0 ≤ _root_.Int.ofNat mvs.length := Int.natCast_nonneg _
    change __points_to b p mvs q b ofs • res b ofs = Iris.Discrete.CMRA.unit
    rw [points_to_outbound b p mvs q ofs (by omega),
      FRESH ofs (by omega), Iris.Discrete.CMRA.unit_left_id]

private theorem store_init_data_fresh_valid (genv : GEnv.t.{0})
    (res : __pointstoRA) (b : block) (p : _root_.Int) (oq : Option Iris.Std.Qp)
    (id : init_data) (out : __pointstoRA)
    (STORE : MemA.store_init_data genv res b p oq id = some out)
    (V : ✓ res)
    (FRESH : ∀ ofs, p ≤ ofs → res b ofs = Iris.Discrete.CMRA.unit)
    (Q : ∀ q, oq = some q → q ≤ 1) :
    ✓ out ∧
      (∀ ofs, p + init_data_size id ≤ ofs → out b ofs = Iris.Discrete.CMRA.unit) ∧
      ∀ k, b ≠ k → ∀ ofs, out k ofs = res k ofs := by
  have UNCHANGED (EQ : out = res) :
      ✓ out ∧
        (∀ ofs, p + init_data_size id ≤ ofs → out b ofs = Iris.Discrete.CMRA.unit) ∧
        ∀ k, b ≠ k → ∀ ofs, out k ofs = res k ofs := by
    subst out
    constructor
    · exact V
    · constructor
      · intro ofs RANGE
        exact FRESH ofs (by
          have Hsize := init_data_size_pos id
          omega)
      · intros
        rfl
  have POINTS (mvs : List memval) (q : Iris.Std.Qp)
      (EQ : out = __points_to b p mvs q • res)
      (LEN : _root_.Int.ofNat mvs.length = init_data_size id)
      (QLE : q ≤ 1) :
      ✓ out ∧
        (∀ ofs, p + init_data_size id ≤ ofs → out b ofs = Iris.Discrete.CMRA.unit) ∧
        ∀ k, b ≠ k → ∀ ofs, out k ofs = res k ofs := by
    subst out
    have Hvalid := add_points_fresh_valid res b p mvs q V QLE FRESH
    refine ⟨Hvalid.1, ?_, ?_⟩
    · simpa only [LEN] using! Hvalid.2
    · intro k NE ofs
      change __points_to b p mvs q k ofs • res k ofs = res k ofs
      rw [points_to_diff_blk b k p mvs q ofs NE, Iris.Discrete.CMRA.unit_left_id]
  cases id with
  | Init_int8 n =>
      by_cases H : align_chunk Mint8unsigned ∣ p
      · cases oq with
        | none =>
            simp only [MemA.store_init_data, H, ↓reduceIte,
              Option.some.injEq] at STORE
            exact UNCHANGED STORE.symm
        | some q =>
            simp only [MemA.store_init_data, H, ↓reduceIte,
              Option.some.injEq] at STORE
            apply POINTS (encode_val Mint8unsigned (Vint n)) q STORE.symm
            · rw [encode_val_length]
              simp [size_chunk_nat, size_chunk, init_data_size]
            · exact Q q rfl
      · simp [MemA.store_init_data, H] at STORE
  | Init_int16 n =>
      by_cases H : align_chunk Mint16unsigned ∣ p
      · cases oq with
        | none =>
            simp only [MemA.store_init_data, H, ↓reduceIte,
              Option.some.injEq] at STORE
            exact UNCHANGED STORE.symm
        | some q =>
            simp only [MemA.store_init_data, H, ↓reduceIte,
              Option.some.injEq] at STORE
            apply POINTS (encode_val Mint16unsigned (Vint n)) q STORE.symm
            · rw [encode_val_length]
              simp [size_chunk_nat, size_chunk, init_data_size]
            · exact Q q rfl
      · simp [MemA.store_init_data, H] at STORE
  | Init_int32 n =>
      by_cases H : align_chunk Mint32 ∣ p
      · cases oq with
        | none =>
            simp only [MemA.store_init_data, H, ↓reduceIte,
              Option.some.injEq] at STORE
            exact UNCHANGED STORE.symm
        | some q =>
            simp only [MemA.store_init_data, H, ↓reduceIte,
              Option.some.injEq] at STORE
            apply POINTS (encode_val Mint32 (Vint n)) q STORE.symm
            · rw [encode_val_length]
              simp [size_chunk_nat, size_chunk, init_data_size]
            · exact Q q rfl
      · simp [MemA.store_init_data, H] at STORE
  | Init_int64 n =>
      by_cases H : align_chunk Mint64 ∣ p
      · cases oq with
        | none =>
            simp only [MemA.store_init_data, H, ↓reduceIte,
              Option.some.injEq] at STORE
            exact UNCHANGED STORE.symm
        | some q =>
            simp only [MemA.store_init_data, H, ↓reduceIte,
              Option.some.injEq] at STORE
            apply POINTS (encode_val Mint64 (Vlong n)) q STORE.symm
            · rw [encode_val_length]
              simp [size_chunk_nat, size_chunk, init_data_size]
            · exact Q q rfl
      · simp [MemA.store_init_data, H] at STORE
  | Init_float32 f =>
      by_cases H : align_chunk Mfloat32 ∣ p
      · cases oq with
        | none =>
            simp only [MemA.store_init_data, H, ↓reduceIte,
              Option.some.injEq] at STORE
            exact UNCHANGED STORE.symm
        | some q =>
            simp only [MemA.store_init_data, H, ↓reduceIte,
              Option.some.injEq] at STORE
            apply POINTS (encode_val Mfloat32 (Vsingle f)) q STORE.symm
            · rw [encode_val_length]
              simp [size_chunk_nat, size_chunk, init_data_size]
            · exact Q q rfl
      · simp [MemA.store_init_data, H] at STORE
  | Init_float64 f =>
      by_cases H : align_chunk Mfloat64 ∣ p
      · cases oq with
        | none =>
            simp only [MemA.store_init_data, H, ↓reduceIte,
              Option.some.injEq] at STORE
            exact UNCHANGED STORE.symm
        | some q =>
            simp only [MemA.store_init_data, H, ↓reduceIte,
              Option.some.injEq] at STORE
            apply POINTS (encode_val Mfloat64 (Vfloat f)) q STORE.symm
            · rw [encode_val_length]
              simp [size_chunk_nat, size_chunk, init_data_size]
            · exact Q q rfl
      · simp [MemA.store_init_data, H] at STORE
  | Init_space z =>
      cases oq with
      | none =>
          simp only [MemA.store_init_data, Option.some.injEq] at STORE
          exact UNCHANGED STORE.symm
      | some q =>
          simp only [MemA.store_init_data, Option.some.injEq] at STORE
          apply POINTS
            (List.replicate z.toNat (memval.Byte Byte.zero)) q STORE.symm
          · simp only [List.length_replicate, init_data_size]
            exact Int.ofNat_toNat z
          · exact Q q rfl
  | Init_addrof symb ofs =>
      cases Hfind : (CEnv.load_genvenv genv).id2blk
          (Clightdefs.string_of_ident symb) with
      | none => simp [MemA.store_init_data, Hfind] at STORE
      | some b' =>
          by_cases H : align_chunk Mptr ∣ p
          · cases oq with
            | none =>
                simp only [MemA.store_init_data, Hfind, H, ↓reduceIte,
                  Option.some.injEq] at STORE
                exact UNCHANGED STORE.symm
            | some q =>
                simp only [MemA.store_init_data, Hfind, H, ↓reduceIte,
                  Option.some.injEq] at STORE
                apply POINTS
                  (encode_val Mptr (Vptr (Pos.of_succ_nat b') ofs)) q STORE.symm
                · rw [encode_val_length]
                  cases hptr : Archi.ptr64 <;>
                    simp [size_chunk_nat, size_chunk, Mptr, init_data_size, hptr]
                · exact Q q rfl
          · simp [MemA.store_init_data, Hfind, H] at STORE

private theorem store_init_data_list_fresh_valid (genv : GEnv.t.{0})
    (res : __pointstoRA) (b : block) (p : _root_.Int) (oq : Option Iris.Std.Qp)
    (l : List init_data) (out : __pointstoRA)
    (STORE : MemA.store_init_data_list genv res b p oq l = some out)
    (V : ✓ res)
    (FRESH : ∀ ofs, p ≤ ofs → res b ofs = Iris.Discrete.CMRA.unit)
    (Q : ∀ q, oq = some q → q ≤ 1) :
    ✓ out ∧
      (∀ ofs, p + init_data_list_size l ≤ ofs → out b ofs = Iris.Discrete.CMRA.unit) ∧
      ∀ k, b ≠ k → ∀ ofs, out k ofs = res k ofs := by
  induction l generalizing res p out with
  | nil =>
      simp only [MemA.store_init_data_list, Option.some.injEq] at STORE
      subst out
      constructor
      · exact V
      · constructor
        · intro ofs RANGE
          apply FRESH ofs
          simpa [init_data_list_size] using! RANGE
        · intros
          rfl
  | cons id l ih =>
      simp only [MemA.store_init_data_list] at STORE
      cases Hstore : MemA.store_init_data genv res b p oq id with
      | none => simp [Hstore] at STORE
      | some res' =>
          simp only [Hstore, Option.bind_some] at STORE
          have Hstep := store_init_data_fresh_valid genv res b p oq id res'
            Hstore V FRESH Q
          have Hrec := ih res' (p + init_data_size id) out STORE
            Hstep.1 Hstep.2.1
          refine ⟨Hrec.1, ?_, ?_⟩
          · simpa only [init_data_list_size, _root_.Int.add_assoc] using! Hrec.2.1
          · intro k NE ofs
            rw [Hrec.2.2 k NE ofs, Hstep.2.2 k NE ofs]

private theorem combine_point_fresh (p r : __pointstoRA) (b : block)
    (VP : ✓ p) (VR : ✓ r)
    (PFRESH : p b = Iris.Discrete.CMRA.unit)
    (RDIFF : ∀ k, b ≠ k → r k = Iris.Discrete.CMRA.unit) : ✓ (p • r) := by
  intro k ofs
  change ✓ (p k ofs • r k ofs)
  by_cases Hk : k = b
  · subst k
    have HP : p b ofs = Iris.Discrete.CMRA.unit := congrFun PFRESH ofs
    rw [HP, Iris.Discrete.CMRA.unit_left_id]
    exact VR b ofs
  · have HR : r k ofs = Iris.Discrete.CMRA.unit := congrFun (RDIFF k (Ne.symm Hk)) ofs
    rw [HR, Iris.Discrete.CMRA.unit_right_id]
    exact VP k ofs

private theorem alloc_globals_point_invariant (genv : GEnv.t.{0})
    (res out : __pointstoRA × __allocatedRA × _blocksizeRA)
    (b : block) (sk : GEnv.t.{0})
    (ALLOC : MemA.alloc_globals genv res b sk = some out)
    (VP : ✓ res.1)
    (FRESH : ∀ k, b.toNat ≤ k.toNat → res.1 k = Iris.Discrete.CMRA.unit) :
    ✓ out.1 ∧
      ∀ k, b.toNat + sk.length ≤ k.toNat → out.1 k = Iris.Discrete.CMRA.unit := by
  induction sk generalizing res out b with
  | nil =>
      simp only [MemA.alloc_globals, Option.some.injEq] at ALLOC
      subst out
      exact ⟨VP, fun k H => FRESH k (by simpa using! H)⟩
  | cons hd sk ih =>
      rcases hd with ⟨name, raw⟩
      simp only [MemA.alloc_globals] at ALLOC
      cases Hcast : Any.downcast
          (T := globdef Clight.fundef Ctypes.type) raw with
      | none =>
          let pendingSize : _blocksizeRA := fun ob =>
            match ob with
            | some k => if k = b then some Pending else Iris.Discrete.CMRA.unit
            | none => Iris.Discrete.CMRA.unit
          have Hrec := ih (res.1, res.2.1, res.2.2 • pendingSize) out b.succ
            (by simpa only [Hcast, pendingSize] using! ALLOC) VP
            (fun k H => FRESH k (by rw [Pos.succ_toNat] at H; omega))
          refine ⟨Hrec.1, ?_⟩
          intro k H
          apply Hrec.2 k
          simp only [List.length_cons] at H ⊢
          rw [Pos.succ_toNat]
          omega
      | some gd =>
          cases gd with
          | Gfun f =>
              have Hrec := ih
                (res.1,
                  res.2.1 • __allocated_with b Unfreeable ((1 : Iris.Std.Qp) / 2),
                  res.2.2 • __has_size (some b) 1)
                out b.succ (by simpa [Hcast, MemA.alloc_global] using! ALLOC)
                VP (fun k H => FRESH k (by rw [Pos.succ_toNat] at H; omega))
              refine ⟨Hrec.1, ?_⟩
              intro k H
              apply Hrec.2 k
              simp only [List.length_cons] at H ⊢
              rw [Pos.succ_toNat]
              omega
          | Gvar v =>
              rw [Hcast] at ALLOC
              dsimp only [MemA.alloc_global] at ALLOC
              let oq : Option Iris.Std.Qp :=
                match Genv.perm_globvar v with
                | Freeable | Writable => some 1
                | Readable => some ((1 : Iris.Std.Qp) / 2)
                | Nonempty => none
              change
                (match
                    (match MemA.store_init_data_list genv
                        (Iris.Discrete.CMRA.unit : __pointstoRA) b 0 oq v.gvar_init with
                     | some r => some
                         (res.1 • r,
                          res.2.1 • __allocated_with b Unfreeable
                            ((1 : Iris.Std.Qp) / 2),
                          res.2.2 • __has_size (some b)
                            (init_data_list_size v.gvar_init))
                     | none => none) with
                 | some res' => MemA.alloc_globals genv res' b.succ sk
                 | none => none) = some out at ALLOC
              cases Hstore : MemA.store_init_data_list genv
                  (Iris.Discrete.CMRA.unit : __pointstoRA) b 0 oq v.gvar_init with
              | none =>
                  rw [Hstore] at ALLOC
                  simp at ALLOC
              | some r =>
                  rw [Hstore] at ALLOC
                  simp only at ALLOC
                  have HQ : ∀ q, oq = some q → q ≤ 1 := by
                    intro q Hq
                    cases Hp : Genv.perm_globvar v with
                    | Freeable =>
                        simp only [oq, Hp, Option.some.injEq] at Hq
                        subst q
                        exact le_rfl
                    | Writable =>
                        simp only [oq, Hp, Option.some.injEq] at Hq
                        subst q
                        exact le_rfl
                    | Readable =>
                        simp only [oq, Hp, Option.some.injEq] at Hq
                        subst q
                        exact Iris.Std.Qp.div_le 1 2
                          ((Iris.Std.pos_to_Qp_inj_le Pos.xH (Pos.xH~0)).mp
                            (by decide))
                    | Nonempty => simp [oq, Hp] at Hq
                  have Hr := store_init_data_list_fresh_valid genv
                    (Iris.Discrete.CMRA.unit : __pointstoRA) b 0 oq v.gvar_init r Hstore
                    Iris.Discrete.CMRA.unit_valid (by intro ofs _; rfl) HQ
                  have VP' : ✓ (res.1 • r) :=
                    combine_point_fresh res.1 r b VP Hr.1
                      (FRESH b (by omega))
                      (fun k NE => funext fun ofs => by
                        simpa using! Hr.2.2 k NE ofs)
                  have FRESH' : ∀ k, b.succ.toNat ≤ k.toNat →
                      (res.1 • r) k = Iris.Discrete.CMRA.unit := by
                    intro k Hk
                    have Hne : b ≠ k := by
                      intro EQ
                      subst k
                      rw [Pos.succ_toNat] at Hk
                      omega
                    funext ofs
                    change res.1 k ofs • r k ofs = Iris.Discrete.CMRA.unit
                    have HP : res.1 k ofs = Iris.Discrete.CMRA.unit := congrFun
                      (FRESH k (by rw [Pos.succ_toNat] at Hk; omega)) ofs
                    have HR : r k ofs = Iris.Discrete.CMRA.unit := by
                      simpa using! Hr.2.2 k Hne ofs
                    rw [HP, HR, Iris.Discrete.CMRA.unit_left_id]
                  have Hrec := ih
                    (res.1 • r,
                      res.2.1 • __allocated_with b Unfreeable ((1 : Iris.Std.Qp) / 2),
                      res.2.2 • __has_size (some b)
                        (init_data_list_size v.gvar_init))
                    out b.succ
                    ALLOC
                    VP' FRESH'
                  refine ⟨Hrec.1, ?_⟩
                  intro k H
                  apply Hrec.2 k
                  simp only [List.length_cons] at H ⊢
                  rw [Pos.succ_toNat]
                  omega

@[rocq_alias valid_point]
theorem valid_point (sk' sk : GEnv.t.{0}) (p : __pointstoRA)
    (a : __allocatedRA) (s : _blocksizeRA)
    (SUCC : MemA.alloc_globals sk'
      ((Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit) :
        __pointstoRA × __allocatedRA × _blocksizeRA)
      Pos.P1 sk = some (p, a, s)) : ✓ p := by
  have H := alloc_globals_point_invariant sk'
    ((Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit) :
      __pointstoRA × __allocatedRA × _blocksizeRA)
    (p, a, s) Pos.P1 sk SUCC Iris.Discrete.CMRA.unit_valid (by intros; rfl)
  exact H.1

private theorem qp_half_le_one : ((1 : Iris.Std.Qp) / 2) ≤ 1 :=
  Iris.Std.Qp.div_le 1 2
    ((Iris.Std.pos_to_Qp_inj_le Pos.xH (Pos.xH~0)).mp (by decide))

private theorem alloc_global_allocated_eq (genv : GEnv.t.{0})
    (res out : __pointstoRA × __allocatedRA × _blocksizeRA) (b : block)
    (gd : globdef Clight.fundef Ctypes.type)
    (ALLOC : MemA.alloc_global genv res b gd = some out) :
    out.2.1 =
      res.2.1 • __allocated_with b Unfreeable ((1 : Iris.Std.Qp) / 2) := by
  cases gd with
  | Gfun f =>
      simp [MemA.alloc_global] at ALLOC
      subst out
      rfl
  | Gvar v =>
      simp only [MemA.alloc_global] at ALLOC
      split at ALLOC
      next r Hstore =>
        simp only [Option.some.injEq] at ALLOC
        subst out
        rfl
      next Hstore => contradiction

private theorem alloc_globals_allocated_invariant (genv : GEnv.t.{0})
    (res out : __pointstoRA × __allocatedRA × _blocksizeRA)
    (b : block) (sk : GEnv.t.{0})
    (ALLOC : MemA.alloc_globals genv res b sk = some out)
    (VA : ✓ res.2.1)
    (FRESH : ∀ k, b.toNat ≤ k.toNat → res.2.1 k = Iris.Discrete.CMRA.unit) :
    ✓ out.2.1 ∧
      ∀ k, b.toNat + sk.length ≤ k.toNat → out.2.1 k = Iris.Discrete.CMRA.unit := by
  induction sk generalizing res out b with
  | nil =>
      simp only [MemA.alloc_globals, Option.some.injEq] at ALLOC
      subst out
      exact ⟨VA, fun k H => FRESH k (by simpa using! H)⟩
  | cons hd sk ih =>
      rcases hd with ⟨name, raw⟩
      simp only [MemA.alloc_globals] at ALLOC
      cases Hcast : Any.downcast
          (T := globdef Clight.fundef Ctypes.type) raw with
      | none =>
          let pendingSize : _blocksizeRA := fun ob =>
            match ob with
            | some k => if k = b then some Pending else Iris.Discrete.CMRA.unit
            | none => Iris.Discrete.CMRA.unit
          have Hrec := ih (res.1, res.2.1, res.2.2 • pendingSize) out b.succ
            (by simpa only [Hcast, pendingSize] using! ALLOC) VA
            (fun k H => FRESH k (by rw [Pos.succ_toNat] at H; omega))
          refine ⟨Hrec.1, ?_⟩
          intro k H
          apply Hrec.2 k
          simp only [List.length_cons] at H ⊢
          rw [Pos.succ_toNat]
          omega
      | some gd =>
          rw [Hcast] at ALLOC
          simp only at ALLOC
          cases Halloc : MemA.alloc_global genv res b gd with
          | none => simp [Halloc] at ALLOC
          | some res' =>
              simp only [Halloc] at ALLOC
              have HEQ := alloc_global_allocated_eq genv res res' b gd Halloc
              have VA' : ✓ res'.2.1 := by
                rw [HEQ]
                exact allocated_with_wf res.2.1 b Unfreeable ((1 : Iris.Std.Qp) / 2)
                  VA qp_half_le_one (FRESH b (by omega))
              have FRESH' : ∀ k, b.succ.toNat ≤ k.toNat →
                  res'.2.1 k = Iris.Discrete.CMRA.unit := by
                intro k Hk
                have Hne : b ≠ k := by
                  intro EQ
                  subst k
                  rw [Pos.succ_toNat] at Hk
                  omega
                rw [HEQ]
                change res.2.1 k • __allocated_with b Unfreeable
                    ((1 : Iris.Std.Qp) / 2) k = Iris.Discrete.CMRA.unit
                have HA : res.2.1 k = Iris.Discrete.CMRA.unit :=
                  FRESH k (by rw [Pos.succ_toNat] at Hk; omega)
                rw [HA, allocated_with_diff_blk b k Unfreeable
                  ((1 : Iris.Std.Qp) / 2) Hne, Iris.Discrete.CMRA.unit_left_id]
              have Hrec := ih res' out b.succ ALLOC VA' FRESH'
              refine ⟨Hrec.1, ?_⟩
              intro k H
              apply Hrec.2 k
              simp only [List.length_cons] at H ⊢
              rw [Pos.succ_toNat]
              omega

@[rocq_alias valid_alloc]
theorem valid_alloc (sk' sk : GEnv.t.{0}) (p : __pointstoRA)
    (a : __allocatedRA) (s : _blocksizeRA)
    (SUCC : MemA.alloc_globals sk'
      ((Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit) :
        __pointstoRA × __allocatedRA × _blocksizeRA)
      Pos.P1 sk = some (p, a, s)) : ✓ a := by
  have H := alloc_globals_allocated_invariant sk'
    ((Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit) :
      __pointstoRA × __allocatedRA × _blocksizeRA)
    (p, a, s) Pos.P1 sk SUCC Iris.Discrete.CMRA.unit_valid (by intros; rfl)
  exact H.1

private def pending_size (b : block) : _blocksizeRA := fun ob =>
  match ob with
  | some k => if k = b then some Pending else Iris.Discrete.CMRA.unit
  | none => Iris.Discrete.CMRA.unit

private theorem size_add_at_valid (s x : _blocksizeRA) (b : block)
    (VS : ✓ s) (FRESH : s (some b) = Iris.Discrete.CMRA.unit)
    (XV : ✓ x (some b)) (XN : x none = Iris.Discrete.CMRA.unit)
    (XD : ∀ k, b ≠ k → x (some k) = Iris.Discrete.CMRA.unit) : ✓ (s • x) := by
  intro ob
  change ✓ (s ob • x ob)
  cases ob with
  | none =>
      rw [XN, Iris.Discrete.CMRA.unit_right_id]
      exact VS none
  | some k =>
      by_cases Hk : k = b
      · subst k
        rw [FRESH, Iris.Discrete.CMRA.unit_left_id]
        exact XV
      · rw [XD k (Ne.symm Hk), Iris.Discrete.CMRA.unit_right_id]
        exact VS (some k)

private theorem has_size_add_valid (s : _blocksizeRA) (b : block)
    (z : _root_.Int) (VS : ✓ s) (FRESH : s (some b) = Iris.Discrete.CMRA.unit) :
    ✓ (s • __has_size (some b) z) := by
  apply size_add_at_valid s (__has_size (some b) z) b VS FRESH
  · simp only [__has_size, ↓reduceIte]
    exact Iris.Agree.toAgree_valid
  · rfl
  · intro k NE
    simp only [__has_size, if_neg (Ne.symm NE)]
    rfl

private theorem pending_size_add_valid (s : _blocksizeRA) (b : block)
    (VS : ✓ s) (FRESH : s (some b) = Iris.Discrete.CMRA.unit) :
    ✓ (s • pending_size b) := by
  apply size_add_at_valid s (pending_size b) b VS FRESH
  · simp only [pending_size, ↓reduceIte]
    trivial
  · rfl
  · intro k NE
    simp [pending_size, Ne.symm NE]

private theorem alloc_global_size_eq (genv : GEnv.t.{0})
    (res out : __pointstoRA × __allocatedRA × _blocksizeRA) (b : block)
    (gd : globdef Clight.fundef Ctypes.type)
    (ALLOC : MemA.alloc_global genv res b gd = some out) :
    ∃ z, out.2.2 = res.2.2 • __has_size (some b) z := by
  cases gd with
  | Gfun f =>
      simp [MemA.alloc_global] at ALLOC
      subst out
      exact ⟨1, rfl⟩
  | Gvar v =>
      simp only [MemA.alloc_global] at ALLOC
      split at ALLOC
      next r Hstore =>
        simp only [Option.some.injEq] at ALLOC
        subst out
        exact ⟨init_data_list_size v.gvar_init, rfl⟩
      next Hstore => contradiction

private theorem alloc_globals_size_invariant (genv : GEnv.t.{0})
    (res out : __pointstoRA × __allocatedRA × _blocksizeRA)
    (b : block) (sk : GEnv.t.{0})
    (ALLOC : MemA.alloc_globals genv res b sk = some out)
    (VS : ✓ res.2.2) (NONE : res.2.2 none = Iris.Discrete.CMRA.unit)
    (FRESH : ∀ k, b.toNat ≤ k.toNat →
      res.2.2 (some k) = Iris.Discrete.CMRA.unit) :
    ✓ out.2.2 ∧ out.2.2 none = Iris.Discrete.CMRA.unit ∧
      ∀ k, b.toNat + sk.length ≤ k.toNat →
        out.2.2 (some k) = Iris.Discrete.CMRA.unit := by
  induction sk generalizing res out b with
  | nil =>
      simp only [MemA.alloc_globals, Option.some.injEq] at ALLOC
      subst out
      exact ⟨VS, NONE, fun k H => FRESH k (by simpa using! H)⟩
  | cons hd sk ih =>
      rcases hd with ⟨name, raw⟩
      simp only [MemA.alloc_globals] at ALLOC
      cases Hcast : Any.downcast
          (T := globdef Clight.fundef Ctypes.type) raw with
      | none =>
          have VS' : ✓ (res.2.2 • pending_size b) :=
            pending_size_add_valid res.2.2 b VS (FRESH b (by omega))
          have NONE' : (res.2.2 • pending_size b) none = Iris.Discrete.CMRA.unit := by
            change res.2.2 none • pending_size b none = Iris.Discrete.CMRA.unit
            rw [NONE]
            rfl
          have FRESH' : ∀ k, b.succ.toNat ≤ k.toNat →
              (res.2.2 • pending_size b) (some k) = Iris.Discrete.CMRA.unit := by
            intro k Hk
            have Hne : b ≠ k := by
              intro EQ
              subst k
              rw [Pos.succ_toNat] at Hk
              omega
            change res.2.2 (some k) • pending_size b (some k) = Iris.Discrete.CMRA.unit
            rw [FRESH k (by rw [Pos.succ_toNat] at Hk; omega)]
            simp [pending_size, Ne.symm Hne]
          have Hrec := ih
            (res.1, res.2.1, res.2.2 • pending_size b) out b.succ
            (by simpa [Hcast, pending_size] using! ALLOC) VS' NONE' FRESH'
          refine ⟨Hrec.1, Hrec.2.1, ?_⟩
          intro k H
          apply Hrec.2.2 k
          simp only [List.length_cons] at H ⊢
          rw [Pos.succ_toNat]
          omega
      | some gd =>
          rw [Hcast] at ALLOC
          simp only at ALLOC
          cases Halloc : MemA.alloc_global genv res b gd with
          | none => simp [Halloc] at ALLOC
          | some res' =>
              simp only [Halloc] at ALLOC
              obtain ⟨z, HEQ⟩ := alloc_global_size_eq genv res res' b gd Halloc
              have VS' : ✓ res'.2.2 := by
                rw [HEQ]
                exact has_size_add_valid res.2.2 b z VS (FRESH b (by omega))
              have NONE' : res'.2.2 none = Iris.Discrete.CMRA.unit := by
                rw [HEQ]
                change res.2.2 none • __has_size (some b) z none = Iris.Discrete.CMRA.unit
                rw [NONE]
                rfl
              have FRESH' : ∀ k, b.succ.toNat ≤ k.toNat →
                  res'.2.2 (some k) = Iris.Discrete.CMRA.unit := by
                intro k Hk
                have Hne : b ≠ k := by
                  intro EQ
                  subst k
                  rw [Pos.succ_toNat] at Hk
                  omega
                rw [HEQ]
                change res.2.2 (some k) • __has_size (some b) z (some k) =
                  Iris.Discrete.CMRA.unit
                rw [FRESH k (by rw [Pos.succ_toNat] at Hk; omega)]
                simp only [__has_size, if_neg (Ne.symm Hne)]
                rfl
              have Hrec := ih res' out b.succ ALLOC VS' NONE' FRESH'
              refine ⟨Hrec.1, Hrec.2.1, ?_⟩
              intro k H
              apply Hrec.2.2 k
              simp only [List.length_cons] at H ⊢
              rw [Pos.succ_toNat]
              omega

@[rocq_alias valid_size]
theorem valid_size (sk' sk : GEnv.t.{0}) (p : __pointstoRA)
    (a : __allocatedRA) (s : _blocksizeRA)
    (SUCC : MemA.alloc_globals sk'
      ((Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit) :
        __pointstoRA × __allocatedRA × _blocksizeRA)
      Pos.P1 sk = some (p, a, s)) :
    ✓ (s • ((fun k : Option block =>
      match k with
      | some b =>
          if Plt b (Pos.of_succ_nat sk.length) then Iris.Discrete.CMRA.unit
          else some (Pending : oneshotR _root_.Int)
      | none => some (Shot (0 : _root_.Int))) : _blocksizeRA)) := by
  have H := alloc_globals_size_invariant sk'
    ((Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit) :
      __pointstoRA × __allocatedRA × _blocksizeRA)
    (p, a, s) Pos.P1 sk SUCC Iris.Discrete.CMRA.unit_valid rfl (by intros; rfl)
  have HS : ✓ s := by simpa using! H.1
  have Hnone : s none = Iris.Discrete.CMRA.unit := by simpa using! H.2.1
  have Hfresh : ∀ k, Pos.P1.toNat + sk.length ≤ k.toNat →
      s (some k) = Iris.Discrete.CMRA.unit := by simpa using! H.2.2
  intro ob
  cases ob with
  | none =>
      change ✓ (s none • some (Shot (0 : _root_.Int)))
      rw [Hnone, Iris.Discrete.CMRA.unit_left_id]
      exact Iris.Agree.toAgree_valid
  | some b =>
      change ✓ (s (some b) •
        (if Plt b (Pos.of_succ_nat sk.length) then Iris.Discrete.CMRA.unit
         else some (Pending : oneshotR _root_.Int)))
      by_cases HR : Plt b (Pos.of_succ_nat sk.length)
      · rw [if_pos HR, Iris.Discrete.CMRA.unit_right_id]
        exact HS (some b)
      · rw [if_neg HR]
        have Hbound : Pos.P1.toNat + sk.length ≤ b.toNat := by
          unfold Plt at HR
          have Hnat := pos_toNat_ofNat sk.length
          change ¬b.toNat < (Pos.ofNat sk.length).toNat at HR
          have HP1 : Pos.P1.toNat = 1 := rfl
          omega
        rw [Hfresh b Hbound, Iris.Discrete.CMRA.unit_left_id]
        trivial

@[rocq_alias genv_permissions_uncaptured_split]
theorem genv_permissions_uncaptured_split (genv' l l' : GEnv.t.{0})
    (p : block) :
    iprop(genv_permissions_uncaptured («Σ» := «Σ») genv' l p ∗
        genv_permissions_uncaptured genv' l'
          (Pos.of_nat (p.toNat + l.length))) ⊢
      genv_permissions_uncaptured genv' (l ++ l') p := by
  induction l generalizing p l' with
  | nil =>
      simp only [genv_permissions_uncaptured, List.length_nil, Nat.add_zero,
        pos_of_nat_toNat, List.nil_append]
      exact emp_sep.mp
  | cons hd l ih =>
      rcases hd with ⟨name, gd⟩
      simp only [genv_permissions_uncaptured, List.length_cons,
        List.cons_append]
      cases Hcast : Any.downcast
          (T := globdef Clight.fundef Ctypes.type) gd with
      | none =>
          iintro H
          icases H with ⟨A, _⟩
          icases A with %Hfalse
          contradiction
      | some g =>
          cases g with
          | Gfun f =>
              iintro H
              icases H with ⟨A, B⟩
              icases A as (m) ⟨L, A⟩
              iexists m
              isplitl [L]
              · iexact L
              · iapply ih
                isplitl [A]
                · iexact A
                · have Hpos := pos_of_nat_cons_offset p l.length
                  ieval (rewrite [← Hpos])
                  iexact B
          | Gvar v =>
              iintro H
              icases H with ⟨A, B⟩
              icases A with ⟨L, A⟩
              isplitl [L]
              · iexact L
              · iapply ih
                isplitl [A]
                · iexact A
                · have Hpos := pos_of_nat_cons_offset p l.length
                  ieval (rewrite [← Hpos])
                  iexact B

@[rocq_alias genv_points_to_split]
theorem genv_points_to_split (genv' : GEnv.t.{0}) (m : metadata)
    (b : block) (q : Iris.Std.Qp) (i : _root_.Int) (l l' : List init_data) :
    iprop(genv_points_to («Σ» := «Σ») genv' m b q i l ∗
        genv_points_to genv' m b q
          (i + init_data_list_size l) l') ⊢
      genv_points_to genv' m b q i (l ++ l') := by
  induction l generalizing i l' with
  | nil =>
      simp only [genv_points_to, init_data_list_size, _root_.Int.add_zero, List.nil_append]
      iintro ⟨_, H⟩
      iexact H
  | cons id l ih =>
      cases id with
      | Init_int8 n =>
          simp only [List.cons_append, genv_points_to, init_data_list_size,
            init_data_size, _root_.Int.add_assoc]
          iintro H
          icases H with ⟨A, B⟩
          icases A with ⟨P, A⟩
          isplitl [P]
          · iexact P
          · iapply ih
            isplitl [A]
            · iexact A
            · ieval (rewrite [_root_.Int.add_assoc])
              iexact B
      | Init_int16 n =>
          simp only [List.cons_append, genv_points_to, init_data_list_size,
            init_data_size, _root_.Int.add_assoc]
          iintro H
          icases H with ⟨A, B⟩
          icases A with ⟨P, A⟩
          isplitl [P]
          · iexact P
          · iapply ih
            isplitl [A]
            · iexact A
            · ieval (rewrite [_root_.Int.add_assoc])
              iexact B
      | Init_int32 n =>
          simp only [List.cons_append, genv_points_to, init_data_list_size,
            init_data_size, _root_.Int.add_assoc]
          iintro H
          icases H with ⟨A, B⟩
          icases A with ⟨P, A⟩
          isplitl [P]
          · iexact P
          · iapply ih
            isplitl [A]
            · iexact A
            · ieval (rewrite [_root_.Int.add_assoc])
              iexact B
      | Init_int64 n =>
          simp only [List.cons_append, genv_points_to, init_data_list_size,
            init_data_size, _root_.Int.add_assoc]
          iintro H
          icases H with ⟨A, B⟩
          icases A with ⟨P, A⟩
          isplitl [P]
          · iexact P
          · iapply ih
            isplitl [A]
            · iexact A
            · ieval (rewrite [_root_.Int.add_assoc])
              iexact B
      | Init_float32 n =>
          simp only [List.cons_append, genv_points_to, init_data_list_size,
            init_data_size, _root_.Int.add_assoc]
          iintro H
          icases H with ⟨A, B⟩
          icases A with ⟨P, A⟩
          isplitl [P]
          · iexact P
          · iapply ih
            isplitl [A]
            · iexact A
            · ieval (rewrite [_root_.Int.add_assoc])
              iexact B
      | Init_float64 n =>
          simp only [List.cons_append, genv_points_to, init_data_list_size,
            init_data_size, _root_.Int.add_assoc]
          iintro H
          icases H with ⟨A, B⟩
          icases A with ⟨P, A⟩
          isplitl [P]
          · iexact P
          · iapply ih
            isplitl [A]
            · iexact A
            · ieval (rewrite [_root_.Int.add_assoc])
              iexact B
      | Init_space z =>
          simp only [List.cons_append, genv_points_to, init_data_list_size,
            init_data_size, _root_.Int.add_assoc]
          iintro H
          icases H with ⟨A, B⟩
          icases A with ⟨P, A⟩
          isplitl [P]
          · iexact P
          · iapply ih
            isplitl [A]
            · iexact A
            · ieval (rewrite [_root_.Int.add_assoc])
              iexact B
      | Init_addrof symb ofs =>
          simp only [List.cons_append, genv_points_to, init_data_list_size,
            init_data_size, _root_.Int.add_assoc]
          cases (CEnv.load_genvenv genv').id2blk
              (Clightdefs.string_of_ident symb) with
          | none =>
              iintro H
              icases H with ⟨A, _⟩
              icases A with %Hfalse
              contradiction
          | some b' =>
              iintro H
              icases H with ⟨A, B⟩
              icases A with ⟨P, A⟩
              isplitl [P]
              · iexact P
              · iapply ih
                isplitl [A]
                · iexact A
                · ieval (rewrite [_root_.Int.add_assoc])
                  iexact B

@[rocq_alias init_data_list_size_split]
theorem init_data_list_size_split (l1 l2 : List init_data) :
    init_data_list_size (l1 ++ l2) =
      init_data_list_size l1 + init_data_list_size l2 := by
  induction l1 with
  | nil => simp [init_data_list_size]
  | cons i l1 ih =>
      simp only [List.cons_append, init_data_list_size, ih]
      omega

@[rocq_alias store_init_data_access]
theorem store_init_data_access (sk : GEnv.t.{0}) (mem : ClightPlus.mem)
    (b : block) (i : _root_.Int) (a : init_data) (m : ClightPlus.mem)
    (MM : MemI.store_init_data sk mem b i a = some m) :
    mem.mem_access = m.mem_access := by
  cases a with
  | Init_int8 n =>
      exact (Mem.store_access Mint8unsigned mem b i (Vint n) m MM).symm
  | Init_int16 n =>
      exact (Mem.store_access Mint16unsigned mem b i (Vint n) m MM).symm
  | Init_int32 n =>
      exact (Mem.store_access Mint32 mem b i (Vint n) m MM).symm
  | Init_int64 n =>
      exact (Mem.store_access Mint64 mem b i (Vlong n) m MM).symm
  | Init_float32 f =>
      exact (Mem.store_access Mfloat32 mem b i (Vsingle f) m MM).symm
  | Init_float64 f =>
      exact (Mem.store_access Mfloat64 mem b i (Vfloat f) m MM).symm
  | Init_space z =>
      simp only [MemI.store_init_data, Option.some.injEq] at MM
      subst m
      rfl
  | Init_addrof symb ofs =>
      simp only [MemI.store_init_data] at MM
      split at MM
      next b' Hfind =>
        exact (Mem.store_access Mptr mem b i
          (Vptr (Pos.of_succ_nat b') ofs) m MM).symm
      next Hfind => contradiction

private theorem valid_access_iff_align_of_range (mem : ClightPlus.mem)
    (chunk : memory_chunk) (b : block) (i : _root_.Int)
    (RANGE : Mem.range_perm mem b i (i + size_chunk chunk) Cur Freeable) :
    Mem.valid_access mem chunk b i Writable ↔ align_chunk chunk ∣ i := by
  constructor
  · exact fun H => H.2
  · intro ALIGN
    exact ⟨Mem.range_perm_implies mem b i (i + size_chunk chunk)
      Cur Freeable Writable RANGE (perm_F_any Writable), ALIGN⟩

private theorem store_init_data_fail_iff (sk : GEnv.t.{0})
    (mem : ClightPlus.mem) (b : block) (i : _root_.Int)
    (res : __pointstoRA) (oq : Option Iris.Std.Qp) (id : init_data)
    (RANGE : Mem.range_perm mem b i (i + init_data_size id) Cur Freeable) :
    MemI.store_init_data sk mem b i id = none ↔
      MemA.store_init_data sk res b i oq id = none := by
  cases id with
  | Init_int8 n =>
      have HR : Mem.range_perm mem b i (i + size_chunk Mint8unsigned)
          Cur Freeable := by simpa [init_data_size, size_chunk] using! RANGE
      have HIFF := valid_access_iff_align_of_range mem Mint8unsigned b i HR
      cases oq <;>
        simp [MemI.store_init_data, MemA.store_init_data, Mem.store, HIFF]
  | Init_int16 n =>
      have HR : Mem.range_perm mem b i (i + size_chunk Mint16unsigned)
          Cur Freeable := by simpa [init_data_size, size_chunk] using! RANGE
      have HIFF := valid_access_iff_align_of_range mem Mint16unsigned b i HR
      cases oq <;>
        simp [MemI.store_init_data, MemA.store_init_data, Mem.store, HIFF]
  | Init_int32 n =>
      have HR : Mem.range_perm mem b i (i + size_chunk Mint32)
          Cur Freeable := by simpa [init_data_size, size_chunk] using! RANGE
      have HIFF := valid_access_iff_align_of_range mem Mint32 b i HR
      cases oq <;>
        simp [MemI.store_init_data, MemA.store_init_data, Mem.store, HIFF]
  | Init_int64 n =>
      have HR : Mem.range_perm mem b i (i + size_chunk Mint64)
          Cur Freeable := by simpa [init_data_size, size_chunk] using! RANGE
      have HIFF := valid_access_iff_align_of_range mem Mint64 b i HR
      cases oq <;>
        simp [MemI.store_init_data, MemA.store_init_data, Mem.store, HIFF]
  | Init_float32 f =>
      have HR : Mem.range_perm mem b i (i + size_chunk Mfloat32)
          Cur Freeable := by simpa [init_data_size, size_chunk] using! RANGE
      have HIFF := valid_access_iff_align_of_range mem Mfloat32 b i HR
      cases oq <;>
        simp [MemI.store_init_data, MemA.store_init_data, Mem.store, HIFF]
  | Init_float64 f =>
      have HR : Mem.range_perm mem b i (i + size_chunk Mfloat64)
          Cur Freeable := by simpa [init_data_size, size_chunk] using! RANGE
      have HIFF := valid_access_iff_align_of_range mem Mfloat64 b i HR
      cases oq <;>
        simp [MemI.store_init_data, MemA.store_init_data, Mem.store, HIFF]
  | Init_space z =>
      cases oq <;> simp [MemI.store_init_data, MemA.store_init_data]
  | Init_addrof symb ofs =>
      cases Hfind : (CEnv.load_genvenv sk).id2blk
          (Clightdefs.string_of_ident symb) with
      | none => simp [MemI.store_init_data, MemA.store_init_data, Hfind]
      | some b' =>
          have HR : Mem.range_perm mem b i (i + size_chunk Mptr)
              Cur Freeable := by
            cases hptr : Archi.ptr64 <;>
              simpa [init_data_size, size_chunk, Mptr, hptr] using! RANGE
          have HIFF := valid_access_iff_align_of_range mem Mptr b i HR
          cases oq <;>
            simp [MemI.store_init_data, MemA.store_init_data, Mem.store,
              Hfind, HIFF]

@[rocq_alias store_iff]
theorem store_iff (l : List init_data) (sk : GEnv.t.{0})
    (mem : ClightPlus.mem) (b : block) (i : _root_.Int)
    (res : __pointstoRA) (oq : Option Iris.Std.Qp)
    (VALID : Mem.range_perm mem b i (i + init_data_list_size l)
      Cur Freeable) :
    MemI.store_init_data_list sk mem b i l = none ↔
      MemA.store_init_data_list sk res b i oq l = none := by
  induction l generalizing mem i res with
  | nil => simp [MemI.store_init_data_list, MemA.store_init_data_list]
  | cons id l ih =>
      have HHEAD : Mem.range_perm mem b i (i + init_data_size id)
          Cur Freeable := by
        intro ofs Hlo Hhi
        apply VALID ofs Hlo
        change ofs < i + (init_data_size id + init_data_list_size l)
        have Htail := init_data_list_size_pos l
        omega
      have HIFF := store_init_data_fail_iff sk mem b i res oq id HHEAD
      cases HI : MemI.store_init_data sk mem b i id with
      | none =>
          have HA : MemA.store_init_data sk res b i oq id = none := HIFF.mp HI
          simp [MemI.store_init_data_list, MemA.store_init_data_list, HI, HA]
      | some mem' =>
          cases HA : MemA.store_init_data sk res b i oq id with
          | none =>
              have := HIFF.mpr HA
              rw [HI] at this
              contradiction
          | some res' =>
              have VALID' : Mem.range_perm mem' b (i + init_data_size id)
                  (i + init_data_size id + init_data_list_size l)
                  Cur Freeable := by
                have Haccess := store_init_data_access sk mem b i id mem' HI
                intro ofs Hlo Hhi
                unfold Mem.perm
                rw [← Haccess]
                apply VALID ofs
                · have Hsize := init_data_size_pos id
                  omega
                · change ofs < i +
                    (init_data_size id + init_data_list_size l)
                  omega
              simp only [MemI.store_init_data_list, MemA.store_init_data_list,
                HI, HA, Option.bind_some]
              exact ih mem' (i + init_data_size id) res' VALID'

@[rocq_alias alloc_has_perm]
theorem alloc_has_perm (mem : ClightPlus.mem) (b : block)
    (lo hi : _root_.Int) (m' : ClightPlus.mem)
    (MA : Mem.alloc mem lo hi = (m', b)) :
    Mem.range_perm m' b lo hi Cur Freeable := by
  intro ofs Hlo Hhi
  exact Mem.perm_alloc_2 mem lo hi m' b MA ofs Cur ⟨Hlo, Hhi⟩

@[rocq_alias store_zeros_inv]
theorem store_zeros_inv (m : ClightPlus.mem) (b : block)
    (lo sz : _root_.Int)
    (PERM : Mem.range_perm m b lo (lo + sz) Cur Freeable) :
    ∃ m', store_zeros m b lo sz = some m' ∧
      Mem.range_perm m' b lo (lo + sz) Cur Freeable := by
  have WRITABLE : Mem.range_perm m b lo (lo + sz) Cur Writable :=
    Mem.range_perm_implies m b lo (lo + sz) Cur Freeable Writable
      PERM (perm_F_any Writable)
  obtain ⟨m', STORE⟩ := Genv.store_zeros_exists m b lo sz WRITABLE
  refine ⟨m', STORE, ?_⟩
  intro ofs Hlo Hhi
  exact (Genv.store_zeros_perm Cur Freeable b ofs m b lo sz m' STORE).mp
    (PERM ofs Hlo Hhi)

@[rocq_alias store_dl_inv]
theorem store_dl_inv (sk : GEnv.t.{0}) (m m' : ClightPlus.mem)
    (b : block) (lo : _root_.Int) (l : List init_data)
    (PERM : Mem.range_perm m b lo (lo + init_data_list_size l)
      Cur Freeable)
    (MS : MemI.store_init_data_list sk m b lo l = some m') :
    Mem.range_perm m' b lo (lo + init_data_list_size l) Cur Freeable := by
  have ACCESS : m.mem_access = m'.mem_access := by
    clear PERM
    induction l generalizing m m' lo with
    | nil =>
        simp only [MemI.store_init_data_list, Option.some.injEq] at MS
        subst m'
        rfl
    | cons id l ih =>
        simp only [MemI.store_init_data_list] at MS
        cases Hstore : MemI.store_init_data sk m b lo id with
        | none => simp [Hstore] at MS
        | some m1 =>
            simp only [Hstore, Option.bind_some] at MS
            exact (store_init_data_access sk m b lo id m1 Hstore).trans
              (ih m1 m' (lo + init_data_size id) MS)
  intro ofs Hlo Hhi
  unfold Mem.perm
  rw [← ACCESS]
  exact PERM ofs Hlo Hhi

@[rocq_alias alloc_gl_iff]
theorem alloc_gl_iff (sk : GEnv.t.{0}) (mem : ClightPlus.mem)
    (g : globdef Clight.fundef Ctypes.type)
    (res : __pointstoRA × __allocatedRA × _blocksizeRA) :
    MemI.alloc_global sk mem g = none ↔
      MemA.alloc_global sk res mem.nextblock g = none := by
  cases g with
  | Gfun f =>
      rcases Halloc : Mem.alloc mem 0 1 with ⟨m1, b⟩
      have HP := alloc_has_perm mem b 0 1 m1 Halloc
      have HD : ∃ m2, Mem.drop_perm m1 b 0 1 Nonempty = some m2 := by
        unfold Mem.drop_perm
        rw [dif_pos HP]
        exact ⟨Mem.dropPermMem m1 b 0 1 Nonempty HP, rfl⟩
      obtain ⟨m2, HD⟩ := HD
      simp [MemI.alloc_global, MemA.alloc_global, Halloc, HD]
  | Gvar v =>
      let sz := init_data_list_size v.gvar_init
      rcases Halloc : Mem.alloc mem 0 sz with ⟨m1, b⟩
      have HB' : mem.nextblock = b := by
        simpa [Mem.alloc] using! congrArg Prod.snd Halloc
      have HB : b = mem.nextblock := by
        exact HB'.symm
      have HP : Mem.range_perm m1 b 0 (0 + sz) Cur Freeable := by
        simpa using! alloc_has_perm mem b 0 sz m1 Halloc
      obtain ⟨m2, Hzeros, HP2⟩ := store_zeros_inv m1 b 0 sz HP
      let oq : Option Iris.Std.Qp :=
        match Genv.perm_globvar v with
        | Freeable | Writable => some 1
        | Readable => some ((1 : Iris.Std.Qp) / 2)
        | Nonempty => none
      have HIFF := store_iff v.gvar_init sk m2 b 0
        (Iris.Discrete.CMRA.unit : __pointstoRA) oq (by simpa [sz] using! HP2)
      cases HM : MemI.store_init_data_list sk m2 b 0 v.gvar_init with
      | none =>
          have HA : MemA.store_init_data_list sk (Iris.Discrete.CMRA.unit : __pointstoRA)
              b 0 oq v.gvar_init = none := HIFF.mp HM
          have HA' : MemA.store_init_data_list sk (Iris.Discrete.CMRA.unit : __pointstoRA)
              mem.nextblock 0 oq v.gvar_init = none := by
            simpa [HB] using! HA
          have HMI : MemI.alloc_global sk mem (Gvar v) = none := by
            dsimp only [MemI.alloc_global]
            rw [Halloc]
            simp only
            rw [Hzeros]
            simp [HM]
          have HMA : MemA.alloc_global sk res mem.nextblock (Gvar v) = none := by
            unfold MemA.alloc_global
            change
              (match MemA.store_init_data_list sk (Iris.Discrete.CMRA.unit : __pointstoRA)
                  mem.nextblock 0 oq v.gvar_init with
               | some r => some
                   (res.1 • r,
                    res.2.1 • __allocated_with mem.nextblock Unfreeable
                      ((1 : Iris.Std.Qp) / 2),
                    res.2.2 • __has_size (some mem.nextblock)
                      (init_data_list_size v.gvar_init))
               | none => none) = none
            rw [HA']
          rw [HMI, HMA]
          simp
      | some m3 =>
          cases HA : MemA.store_init_data_list sk (Iris.Discrete.CMRA.unit : __pointstoRA)
              b 0 oq v.gvar_init with
          | none =>
              have Hcontra := HIFF.mpr HA
              rw [HM] at Hcontra
              contradiction
          | some r =>
              have HA' : MemA.store_init_data_list sk
                  (Iris.Discrete.CMRA.unit : __pointstoRA) mem.nextblock 0 oq
                  v.gvar_init = some r := by
                simpa [HB] using! HA
              have HP3 : Mem.range_perm m3 b 0 (0 + sz) Cur Freeable := by
                simpa [sz] using! store_dl_inv sk m2 m3 b 0 v.gvar_init
                  (by simpa [sz] using! HP2) HM
              have HD : ∃ m4, Mem.drop_perm m3 b 0 sz
                  (Genv.perm_globvar v) = some m4 := by
                unfold Mem.drop_perm
                have HP3' : Mem.range_perm m3 b 0 sz Cur Freeable := by
                  simpa using! HP3
                rw [dif_pos HP3']
                exact ⟨Mem.dropPermMem m3 b 0 sz (Genv.perm_globvar v) HP3',
                  rfl⟩
              obtain ⟨m4, HD⟩ := HD
              have HD' : Mem.drop_perm m3 b 0
                  (init_data_list_size v.gvar_init) (Genv.perm_globvar v) =
                  some m4 := by simpa [sz] using! HD
              have HMI : MemI.alloc_global sk mem (Gvar v) = some m4 := by
                dsimp only [MemI.alloc_global]
                rw [Halloc]
                simp only
                rw [Hzeros]
                simp [HM, HD']
              have HMA : MemA.alloc_global sk res mem.nextblock (Gvar v) =
                  some
                    (res.1 • r,
                     res.2.1 • __allocated_with mem.nextblock Unfreeable
                       ((1 : Iris.Std.Qp) / 2),
                     res.2.2 • __has_size (some mem.nextblock)
                       (init_data_list_size v.gvar_init)) := by
                unfold MemA.alloc_global
                change
                  (match MemA.store_init_data_list sk
                      (Iris.Discrete.CMRA.unit : __pointstoRA) mem.nextblock 0 oq
                      v.gvar_init with
                   | some r => some
                       (res.1 • r,
                        res.2.1 • __allocated_with mem.nextblock Unfreeable
                          ((1 : Iris.Std.Qp) / 2),
                        res.2.2 • __has_size (some mem.nextblock)
                          (init_data_list_size v.gvar_init))
                   | none => none) = some
                       (res.1 • r,
                        res.2.1 • __allocated_with mem.nextblock Unfreeable
                          ((1 : Iris.Std.Qp) / 2),
                        res.2.2 • __has_size (some mem.nextblock)
                          (init_data_list_size v.gvar_init))
                rw [HA']
              rw [HMI, HMA]
              simp

private theorem store_init_data_nextblock (sk : GEnv.t.{0})
    (m : ClightPlus.mem) (b : block) (i : _root_.Int) (id : init_data)
    (m' : ClightPlus.mem)
    (STORE : MemI.store_init_data sk m b i id = some m') :
    m'.nextblock = m.nextblock := by
  cases id with
  | Init_int8 n => exact Mem.nextblock_store Mint8unsigned m b i (Vint n) m' STORE
  | Init_int16 n => exact Mem.nextblock_store Mint16unsigned m b i (Vint n) m' STORE
  | Init_int32 n => exact Mem.nextblock_store Mint32 m b i (Vint n) m' STORE
  | Init_int64 n => exact Mem.nextblock_store Mint64 m b i (Vlong n) m' STORE
  | Init_float32 f => exact Mem.nextblock_store Mfloat32 m b i (Vsingle f) m' STORE
  | Init_float64 f => exact Mem.nextblock_store Mfloat64 m b i (Vfloat f) m' STORE
  | Init_space z =>
      simp only [MemI.store_init_data, Option.some.injEq] at STORE
      subst m'
      rfl
  | Init_addrof symb ofs =>
      simp only [MemI.store_init_data] at STORE
      split at STORE
      next b' Hfind =>
        exact Mem.nextblock_store Mptr m b i
          (Vptr (Pos.of_succ_nat b') ofs) m' STORE
      next Hfind => contradiction

private theorem store_init_data_list_nextblock (sk : GEnv.t.{0})
    (m : ClightPlus.mem) (b : block) (i : _root_.Int)
    (l : List init_data) (m' : ClightPlus.mem)
    (STORE : MemI.store_init_data_list sk m b i l = some m') :
    m'.nextblock = m.nextblock := by
  induction l generalizing m m' i with
  | nil =>
      simp only [MemI.store_init_data_list, Option.some.injEq] at STORE
      subst m'
      rfl
  | cons id l ih =>
      simp only [MemI.store_init_data_list] at STORE
      cases Hstore : MemI.store_init_data sk m b i id with
      | none => simp [Hstore] at STORE
      | some m1 =>
          simp only [Hstore, Option.bind_some] at STORE
          exact (ih m1 (i + init_data_size id) m' STORE).trans
            (store_init_data_nextblock sk m b i id m1 Hstore)

private theorem drop_perm_nextblock (m : ClightPlus.mem) (b : block)
    (lo hi : _root_.Int) (p : permission) (m' : ClightPlus.mem)
    (DROP : Mem.drop_perm m b lo hi p = some m') :
    m'.nextblock = m.nextblock := by
  unfold Mem.drop_perm at DROP
  split at DROP
  · simp only [Option.some.injEq] at DROP
    subst m'
    rfl
  · contradiction

private theorem alloc_nextblock (m : ClightPlus.mem) (lo hi : _root_.Int)
    (m' : ClightPlus.mem) (b : block)
    (ALLOC : Mem.alloc m lo hi = (m', b)) :
    m'.nextblock = m.nextblock.succ := by
  have H := congrArg (fun x => x.1.nextblock) ALLOC
  symm
  simpa [Mem.alloc] using! H

@[rocq_alias alloc_gl_nextblock]
theorem alloc_gl_nextblock (sk : GEnv.t.{0}) (mem : ClightPlus.mem)
    (g : globdef Clight.fundef Ctypes.type) (m' : ClightPlus.mem)
    (AL : MemI.alloc_global sk mem g = some m') :
    m'.nextblock = mem.nextblock.succ := by
  cases g with
  | Gfun f =>
      simp only [MemI.alloc_global] at AL
      rcases Halloc : Mem.alloc mem 0 1 with ⟨m1, b⟩
      rw [Halloc] at AL
      exact (drop_perm_nextblock m1 b 0 1 Nonempty m' AL).trans
        (alloc_nextblock mem 0 1 m1 b Halloc)
  | Gvar v =>
      simp only [MemI.alloc_global] at AL
      rcases Halloc : Mem.alloc mem 0 (init_data_list_size v.gvar_init) with
        ⟨m1, b⟩
      rw [Halloc] at AL
      cases Hzeros : store_zeros m1 b 0
          (init_data_list_size v.gvar_init) with
      | none => simp [Hzeros] at AL
      | some m2 =>
          simp only [Hzeros, Option.bind_some] at AL
          cases Hlist : MemI.store_init_data_list sk m2 b 0 v.gvar_init with
          | none => simp [Hlist] at AL
          | some m3 =>
              simp only [Hlist, Option.bind_some] at AL
              exact (drop_perm_nextblock m3 b 0
                (init_data_list_size v.gvar_init) (Genv.perm_globvar v) m' AL).trans
                  ((store_init_data_list_nextblock sk m2 b 0 v.gvar_init m3
                    Hlist).trans
                    ((Genv.store_zeros_nextblock m1 b 0
                      (init_data_list_size v.gvar_init) m2 Hzeros).trans
                      (alloc_nextblock mem 0
                        (init_data_list_size v.gvar_init) m1 b Halloc)))

private theorem store_init_data_concrete (sk : GEnv.t.{0})
    (m : ClightPlus.mem) (b : block) (i : _root_.Int) (id : init_data)
    (m' : ClightPlus.mem)
    (STORE : MemI.store_init_data sk m b i id = some m') :
    m'.mem_concrete = m.mem_concrete := by
  cases id with
  | Init_int8 n => exact (Mem.concrete_store Mint8unsigned m m' b i (Vint n) STORE).symm
  | Init_int16 n => exact (Mem.concrete_store Mint16unsigned m m' b i (Vint n) STORE).symm
  | Init_int32 n => exact (Mem.concrete_store Mint32 m m' b i (Vint n) STORE).symm
  | Init_int64 n => exact (Mem.concrete_store Mint64 m m' b i (Vlong n) STORE).symm
  | Init_float32 f => exact (Mem.concrete_store Mfloat32 m m' b i (Vsingle f) STORE).symm
  | Init_float64 f => exact (Mem.concrete_store Mfloat64 m m' b i (Vfloat f) STORE).symm
  | Init_space z =>
      simp only [MemI.store_init_data, Option.some.injEq] at STORE
      subst m'
      rfl
  | Init_addrof symb ofs =>
      simp only [MemI.store_init_data] at STORE
      split at STORE
      next b' Hfind =>
        exact (Mem.concrete_store Mptr m m' b i
          (Vptr (Pos.of_succ_nat b') ofs) STORE).symm
      next Hfind => contradiction

private theorem store_init_data_list_concrete (sk : GEnv.t.{0})
    (m : ClightPlus.mem) (b : block) (i : _root_.Int)
    (l : List init_data) (m' : ClightPlus.mem)
    (STORE : MemI.store_init_data_list sk m b i l = some m') :
    m'.mem_concrete = m.mem_concrete := by
  induction l generalizing m m' i with
  | nil =>
      simp only [MemI.store_init_data_list, Option.some.injEq] at STORE
      subst m'
      rfl
  | cons id l ih =>
      simp only [MemI.store_init_data_list] at STORE
      cases Hstore : MemI.store_init_data sk m b i id with
      | none => simp [Hstore] at STORE
      | some m1 =>
          simp only [Hstore, Option.bind_some] at STORE
          exact (ih m1 (i + init_data_size id) m' STORE).trans
            (store_init_data_concrete sk m b i id m1 Hstore)

private theorem drop_perm_concrete (m : ClightPlus.mem) (b : block)
    (lo hi : _root_.Int) (p : permission) (m' : ClightPlus.mem)
    (DROP : Mem.drop_perm m b lo hi p = some m') :
    m'.mem_concrete = m.mem_concrete := by
  unfold Mem.drop_perm at DROP
  split at DROP
  · simp only [Option.some.injEq] at DROP
    subst m'
    rfl
  · contradiction

private theorem alloc_concrete (m : ClightPlus.mem) (lo hi : _root_.Int)
    (m' : ClightPlus.mem) (b : block)
    (ALLOC : Mem.alloc m lo hi = (m', b)) :
    m'.mem_concrete = m.mem_concrete := by
  have H := congrArg (fun x => x.1.mem_concrete) ALLOC
  symm
  simpa [Mem.alloc] using! H

@[rocq_alias alloc_gl_concrete]
theorem alloc_gl_concrete (sk : GEnv.t.{0}) (mem : ClightPlus.mem)
    (g : globdef Clight.fundef Ctypes.type) (m' : ClightPlus.mem)
    (AL : MemI.alloc_global sk mem g = some m') :
    m'.mem_concrete = mem.mem_concrete := by
  cases g with
  | Gfun f =>
      simp only [MemI.alloc_global] at AL
      rcases Halloc : Mem.alloc mem 0 1 with ⟨m1, b⟩
      rw [Halloc] at AL
      exact (drop_perm_concrete m1 b 0 1 Nonempty m' AL).trans
        (alloc_concrete mem 0 1 m1 b Halloc)
  | Gvar v =>
      simp only [MemI.alloc_global] at AL
      rcases Halloc : Mem.alloc mem 0 (init_data_list_size v.gvar_init) with
        ⟨m1, b⟩
      rw [Halloc] at AL
      cases Hzeros : store_zeros m1 b 0
          (init_data_list_size v.gvar_init) with
      | none => simp [Hzeros] at AL
      | some m2 =>
          simp only [Hzeros, Option.bind_some] at AL
          cases Hlist : MemI.store_init_data_list sk m2 b 0 v.gvar_init with
          | none => simp [Hlist] at AL
          | some m3 =>
              simp only [Hlist, Option.bind_some] at AL
              exact (drop_perm_concrete m3 b 0
                (init_data_list_size v.gvar_init) (Genv.perm_globvar v) m' AL).trans
                  ((store_init_data_list_concrete sk m2 b 0 v.gvar_init m3
                    Hlist).trans
                    ((concrete_store_zeros m1 b 0
                      (init_data_list_size v.gvar_init) m2 Hzeros).symm.trans
                      (alloc_concrete mem 0
                        (init_data_list_size v.gvar_init) m1 b Halloc)))

private theorem store_other_block (chunk : memory_chunk)
    (m : ClightPlus.mem) (b : block) (i : _root_.Int) (v : val)
    (m' : ClightPlus.mem) (STORE : Mem.store chunk m b i v = some m')
    (b' : block) (DIF : b' ≠ b) :
    PMap.get b' m'.mem_access = PMap.get b' m.mem_access ∧
      PMap.get b' m'.mem_contents = PMap.get b' m.mem_contents := by
  unfold Mem.store at STORE
  split at STORE
  · simp only [Option.some.injEq] at STORE
    subst m'
    constructor
    · rfl
    · unfold Mem.storeMem Mem.storeContents
      rw [PMap.gso b' b _ m.mem_contents DIF]
  · contradiction

private theorem store_init_data_other_block (sk : GEnv.t.{0})
    (m : ClightPlus.mem) (b : block) (i : _root_.Int) (id : init_data)
    (m' : ClightPlus.mem)
    (STORE : MemI.store_init_data sk m b i id = some m')
    (b' : block) (DIF : b' ≠ b) :
    PMap.get b' m'.mem_access = PMap.get b' m.mem_access ∧
      PMap.get b' m'.mem_contents = PMap.get b' m.mem_contents := by
  cases id with
  | Init_int8 n => exact store_other_block Mint8unsigned m b i (Vint n) m' STORE b' DIF
  | Init_int16 n => exact store_other_block Mint16unsigned m b i (Vint n) m' STORE b' DIF
  | Init_int32 n => exact store_other_block Mint32 m b i (Vint n) m' STORE b' DIF
  | Init_int64 n => exact store_other_block Mint64 m b i (Vlong n) m' STORE b' DIF
  | Init_float32 f => exact store_other_block Mfloat32 m b i (Vsingle f) m' STORE b' DIF
  | Init_float64 f => exact store_other_block Mfloat64 m b i (Vfloat f) m' STORE b' DIF
  | Init_space z =>
      simp only [MemI.store_init_data, Option.some.injEq] at STORE
      subst m'
      exact ⟨rfl, rfl⟩
  | Init_addrof symb ofs =>
      simp only [MemI.store_init_data] at STORE
      split at STORE
      next b0 Hfind =>
        exact store_other_block Mptr m b i
          (Vptr (Pos.of_succ_nat b0) ofs) m' STORE b' DIF
      next Hfind => contradiction

private theorem store_init_data_list_other_block (sk : GEnv.t.{0})
    (m : ClightPlus.mem) (b : block) (i : _root_.Int)
    (l : List init_data) (m' : ClightPlus.mem)
    (STORE : MemI.store_init_data_list sk m b i l = some m')
    (b' : block) (DIF : b' ≠ b) :
    PMap.get b' m'.mem_access = PMap.get b' m.mem_access ∧
      PMap.get b' m'.mem_contents = PMap.get b' m.mem_contents := by
  induction l generalizing m m' i with
  | nil =>
      simp only [MemI.store_init_data_list, Option.some.injEq] at STORE
      subst m'
      exact ⟨rfl, rfl⟩
  | cons id l ih =>
      simp only [MemI.store_init_data_list] at STORE
      cases Hstore : MemI.store_init_data sk m b i id with
      | none => simp [Hstore] at STORE
      | some m1 =>
          simp only [Hstore, Option.bind_some] at STORE
          have Hhead := store_init_data_other_block sk m b i id m1 Hstore b' DIF
          have Htail := ih m1 (i + init_data_size id) m' STORE
          exact ⟨Htail.1.trans Hhead.1, Htail.2.trans Hhead.2⟩

private theorem store_zeros_nat_other_block (m : ClightPlus.mem)
    (b : block) (i : _root_.Int) (n : Nat) (m' : ClightPlus.mem)
    (STORE : store_zeros_nat m b i n = some m')
    (b' : block) (DIF : b' ≠ b) :
    PMap.get b' m'.mem_access = PMap.get b' m.mem_access ∧
      PMap.get b' m'.mem_contents = PMap.get b' m.mem_contents := by
  induction n generalizing m m' i with
  | zero =>
      simp only [store_zeros_nat, Option.some.injEq] at STORE
      subst m'
      exact ⟨rfl, rfl⟩
  | succ n ih =>
      simp only [store_zeros_nat] at STORE
      cases Hstore : Mem.store Mint8unsigned m b i Vzero with
      | none => simp [Hstore] at STORE
      | some m1 =>
          simp only [Hstore, Option.bind_some] at STORE
          have Hhead := store_other_block Mint8unsigned m b i Vzero m1
            Hstore b' DIF
          have Htail := ih m1 (i + 1) m' STORE
          exact ⟨Htail.1.trans Hhead.1, Htail.2.trans Hhead.2⟩

private theorem store_zeros_other_block (m : ClightPlus.mem) (b : block)
    (i n : _root_.Int) (m' : ClightPlus.mem)
    (STORE : store_zeros m b i n = some m')
    (b' : block) (DIF : b' ≠ b) :
    PMap.get b' m'.mem_access = PMap.get b' m.mem_access ∧
      PMap.get b' m'.mem_contents = PMap.get b' m.mem_contents := by
  exact store_zeros_nat_other_block m b i n.toNat m' STORE b' DIF

private theorem drop_perm_other_block (m : ClightPlus.mem) (b : block)
    (lo hi : _root_.Int) (p : permission) (m' : ClightPlus.mem)
    (DROP : Mem.drop_perm m b lo hi p = some m')
    (b' : block) (DIF : b' ≠ b) :
    PMap.get b' m'.mem_access = PMap.get b' m.mem_access ∧
      PMap.get b' m'.mem_contents = PMap.get b' m.mem_contents := by
  unfold Mem.drop_perm at DROP
  split at DROP
  · simp only [Option.some.injEq] at DROP
    subst m'
    constructor
    · unfold Mem.dropPermMem Mem.dropAccessMap
      rw [PMap.gso b' b _ m.mem_access DIF]
    · rfl
  · contradiction

private theorem alloc_other_block (m : ClightPlus.mem) (lo hi : _root_.Int)
    (m' : ClightPlus.mem) (b : block)
    (ALLOC : Mem.alloc m lo hi = (m', b))
    (b' : block) (DIF : b' ≠ b) :
    PMap.get b' m'.mem_access = PMap.get b' m.mem_access ∧
      PMap.get b' m'.mem_contents = PMap.get b' m.mem_contents := by
  have HB' : m.nextblock = b := by
    simpa [Mem.alloc] using! congrArg Prod.snd ALLOC
  have HB : b = m.nextblock := HB'.symm
  have HM := congrArg Prod.fst ALLOC
  simp only [Mem.alloc] at HM
  subst m'
  constructor
  · unfold Mem.allocAccessMap
    rw [PMap.gso b' m.nextblock _ m.mem_access (by simpa [HB] using! DIF)]
  · unfold Mem.allocContents
    rw [PMap.gso b' m.nextblock _ m.mem_contents (by simpa [HB] using! DIF)]

@[rocq_alias alloc_gl_unmodified]
theorem alloc_gl_unmodified (sk : GEnv.t.{0}) (mem : ClightPlus.mem)
    (v : globvar Ctypes.type) (m0 : ClightPlus.mem) (b : block)
    (AL : MemI.alloc_global sk mem (Gvar v) = some m0)
    (DIF : b ≠ mem.nextblock) :
    PMap.get b m0.mem_access = PMap.get b mem.mem_access ∧
      PMap.get b m0.mem_contents = PMap.get b mem.mem_contents := by
  simp only [MemI.alloc_global] at AL
  rcases Halloc : Mem.alloc mem 0 (init_data_list_size v.gvar_init) with
    ⟨m1, b0⟩
  rw [Halloc] at AL
  have HB' : mem.nextblock = b0 := by
    simpa [Mem.alloc] using! congrArg Prod.snd Halloc
  have HB : b0 = mem.nextblock := HB'.symm
  have DIF' : b ≠ b0 := by simpa [HB] using! DIF
  cases Hzeros : store_zeros m1 b0 0 (init_data_list_size v.gvar_init) with
  | none => simp [Hzeros] at AL
  | some m2 =>
      simp only [Hzeros, Option.bind_some] at AL
      cases Hlist : MemI.store_init_data_list sk m2 b0 0 v.gvar_init with
      | none => simp [Hlist] at AL
      | some m3 =>
          simp only [Hlist, Option.bind_some] at AL
          have Hdrop := drop_perm_other_block m3 b0 0
            (init_data_list_size v.gvar_init) (Genv.perm_globvar v) m0 AL b DIF'
          have Hinit := store_init_data_list_other_block sk m2 b0 0
            v.gvar_init m3 Hlist b DIF'
          have Hzero := store_zeros_other_block m1 b0 0
            (init_data_list_size v.gvar_init) m2 Hzeros b DIF'
          have Hnew := alloc_other_block mem 0
            (init_data_list_size v.gvar_init) m1 b0 Halloc b DIF'
          exact ⟨Hdrop.1.trans (Hinit.1.trans (Hzero.1.trans Hnew.1)),
            Hdrop.2.trans (Hinit.2.trans (Hzero.2.trans Hnew.2))⟩

private theorem store_zeros_nat_access (m : ClightPlus.mem) (b : block)
    (i : _root_.Int) (n : Nat) (m' : ClightPlus.mem)
    (STORE : store_zeros_nat m b i n = some m') :
    m.mem_access = m'.mem_access := by
  induction n generalizing m m' i with
  | zero =>
      simp only [store_zeros_nat, Option.some.injEq] at STORE
      subst m'
      rfl
  | succ n ih =>
      simp only [store_zeros_nat] at STORE
      cases Hstore : Mem.store Mint8unsigned m b i Vzero with
      | none => simp [Hstore] at STORE
      | some m1 =>
          simp only [Hstore, Option.bind_some] at STORE
          exact (Mem.store_access Mint8unsigned m b i Vzero m1 Hstore).symm.trans
            (ih m1 (i + 1) m' STORE)

private theorem store_zeros_access (m : ClightPlus.mem) (b : block)
    (i n : _root_.Int) (m' : ClightPlus.mem)
    (STORE : store_zeros m b i n = some m') :
    m.mem_access = m'.mem_access := by
  exact store_zeros_nat_access m b i n.toNat m' STORE

private theorem store_init_data_list_access (sk : GEnv.t.{0})
    (m : ClightPlus.mem) (b : block) (i : _root_.Int)
    (l : List init_data) (m' : ClightPlus.mem)
    (STORE : MemI.store_init_data_list sk m b i l = some m') :
    m.mem_access = m'.mem_access := by
  induction l generalizing m m' i with
  | nil =>
      simp only [MemI.store_init_data_list, Option.some.injEq] at STORE
      subst m'
      rfl
  | cons id l ih =>
      simp only [MemI.store_init_data_list] at STORE
      cases Hstore : MemI.store_init_data sk m b i id with
      | none => simp [Hstore] at STORE
      | some m1 =>
          simp only [Hstore, Option.bind_some] at STORE
          exact (store_init_data_access sk m b i id m1 Hstore).trans
            (ih m1 (i + init_data_size id) m' STORE)

@[rocq_alias alloc_gl_modified_access]
theorem alloc_gl_modified_access (sk : GEnv.t.{0}) (mem : ClightPlus.mem)
    (v : globvar Ctypes.type) (m0 : ClightPlus.mem)
    (AL : MemI.alloc_global sk mem (Gvar v) = some m0) :
    (∀ ofs (RAN : 0 ≤ ofs ∧
        ofs < init_data_list_size v.gvar_init),
      PMap.get mem.nextblock m0.mem_access ofs Cur =
        some (Genv.perm_globvar v)) ∧
    (∀ ofs (RAN : ¬ (0 ≤ ofs ∧
        ofs < init_data_list_size v.gvar_init)),
      PMap.get mem.nextblock m0.mem_access ofs Cur = none) := by
  simp only [MemI.alloc_global] at AL
  rcases Halloc : Mem.alloc mem 0 (init_data_list_size v.gvar_init) with
    ⟨m1, b⟩
  rw [Halloc] at AL
  have HB' : mem.nextblock = b := by
    simpa [Mem.alloc] using! congrArg Prod.snd Halloc
  have Hfresh (ofs : _root_.Int) :
      PMap.get b m1.mem_access ofs Cur =
        Mem.allocAccess 0 (init_data_list_size v.gvar_init) ofs Cur := by
    have HM := congrArg Prod.fst Halloc
    simp only [Mem.alloc] at HM
    rw [← HM]
    unfold Mem.allocAccessMap
    rw [← HB']
    rw [PMap.gss]
  cases Hzeros : store_zeros m1 b 0
      (init_data_list_size v.gvar_init) with
  | none => simp [Hzeros] at AL
  | some m2 =>
      simp only [Hzeros, Option.bind_some] at AL
      cases Hlist : MemI.store_init_data_list sk m2 b 0 v.gvar_init with
      | none => simp [Hlist] at AL
      | some m3 =>
          simp only [Hlist, Option.bind_some] at AL
          have Hzero := store_zeros_access m1 b 0
            (init_data_list_size v.gvar_init) m2 Hzeros
          have Hinit := store_init_data_list_access sk m2 b 0
            v.gvar_init m3 Hlist
          unfold Mem.drop_perm at AL
          split at AL
          next HP =>
            simp only [Option.some.injEq] at AL
            subst m0
            rw [HB']
            constructor
            · intro ofs RAN
              unfold Mem.dropPermMem Mem.dropAccessMap
              rw [PMap.gss]
              simp [Mem.dropAccessAt, Mem.inInterval, RAN]
            · intro ofs RAN
              unfold Mem.dropPermMem Mem.dropAccessMap
              rw [PMap.gss]
              simp only [Mem.dropAccessAt]
              rw [if_neg (by simpa [Mem.inInterval] using! RAN)]
              rw [← Hinit, ← Hzero, Hfresh]
              simp [Mem.allocAccess, RAN]
          next HP => contradiction

@[rocq_alias init_data_to_memval]
def init_data_to_memval (genv : GEnv.t.{0}) : init_data → Option (List memval)
  | Init_int8 n => some (encode_val Mint8unsigned (Vint n))
  | Init_int16 n => some (encode_val Mint16unsigned (Vint n))
  | Init_int32 n => some (encode_val Mint32 (Vint n))
  | Init_int64 n => some (encode_val Mint64 (Vlong n))
  | Init_float32 n => some (encode_val Mfloat32 (Vsingle n))
  | Init_float64 n => some (encode_val Mfloat64 (Vfloat n))
  | Init_space z => some (List.replicate z.toNat (memval.Byte Byte.zero))
  | Init_addrof symb ofs =>
      match (CEnv.load_genvenv genv).id2blk (Clightdefs.string_of_ident symb) with
      | some b' => some (encode_val Mptr (Vptr (Pos.of_succ_nat b') ofs))
      | none => none

@[rocq_alias option_list_map]
def option_list_map {A : Type _} : List (Option A) → Option (List A)
  | [] => some []
  | some h :: t =>
      match option_list_map t with
      | some t' => some (h :: t')
      | none => none
  | none :: _ => none

@[rocq_alias init_data_list_to_memval_list]
def init_data_list_to_memval_list (sk : GEnv.t.{0})
    (idl : List init_data) : Option (List memval) :=
  (option_list_map (idl.map (init_data_to_memval sk))).map List.flatten

private theorem store_init_data_none_eq (sk : GEnv.t.{0})
    (c1 c2 : __pointstoRA) (b : block) (i : _root_.Int) (id : init_data)
    (STORE : MemA.store_init_data sk c1 b i none id = some c2) : c1 = c2 := by
  cases id <;> simp_all [MemA.store_init_data]
  split at STORE <;> simp_all

@[rocq_alias store_init_data_list_nonempty]
theorem store_init_data_list_nonempty (sk : GEnv.t.{0}) (b : block)
    (i : _root_.Int) (l : List init_data) (c1 c2 : __pointstoRA)
    (MS : MemA.store_init_data_list sk c1 b i none l = some c2) :
    c1 = c2 := by
  induction l generalizing c1 c2 i with
  | nil =>
      simp only [MemA.store_init_data_list, Option.some.injEq] at MS
      exact MS
  | cons id l ih =>
      simp only [MemA.store_init_data_list] at MS
      cases Hstore : MemA.store_init_data sk c1 b i none id with
      | none => simp [Hstore] at MS
      | some c =>
          simp only [Hstore, Option.bind_some] at MS
          have HEQ := store_init_data_none_eq sk c1 c b i id Hstore
          subst c
          exact ih (i + init_data_size id) c1 c2 MS

private theorem add_points_diff_block (res : __pointstoRA) (b b' : block)
    (p : _root_.Int) (mvs : List memval) (q : Iris.Std.Qp) (DIF : b ≠ b')
    (z : _root_.Int) :
    (__points_to b p mvs q • res) b' z = res b' z := by
  change __points_to b p mvs q b' z • res b' z = res b' z
  rw [points_to_diff_blk b b' p mvs q z DIF, Iris.Discrete.CMRA.unit_left_id]

private theorem store_init_data_diff_block_eq (sk : GEnv.t.{0})
    (b b' : block) (i : _root_.Int) (id : init_data)
    (c1 c2 : __pointstoRA) (o : Option Iris.Std.Qp) (DIF : b ≠ b')
    (STORE : MemA.store_init_data sk c1 b i o id = some c2) :
    ∀ z, c1 b' z = c2 b' z := by
  have UNCHANGED (EQ : c2 = c1) : ∀ z, c1 b' z = c2 b' z := by
    subst c2
    intro
    rfl
  have POINTS (mvs : List memval) (q : Iris.Std.Qp)
      (EQ : c2 = __points_to b i mvs q • c1) :
      ∀ z, c1 b' z = c2 b' z := by
    subst c2
    intro z
    exact (add_points_diff_block c1 b b' i mvs q DIF z).symm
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
            exact POINTS _ q STORE.symm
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
            exact POINTS _ q STORE.symm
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
            exact POINTS _ q STORE.symm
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
            exact POINTS _ q STORE.symm
      · simp [MemA.store_init_data, H] at STORE
  | Init_float32 f =>
      by_cases H : align_chunk Mfloat32 ∣ i
      · cases o with
        | none =>
            simp only [MemA.store_init_data, H, ↓reduceIte,
              Option.some.injEq] at STORE
            exact UNCHANGED STORE.symm
        | some q =>
            simp only [MemA.store_init_data, H, ↓reduceIte,
              Option.some.injEq] at STORE
            exact POINTS _ q STORE.symm
      · simp [MemA.store_init_data, H] at STORE
  | Init_float64 f =>
      by_cases H : align_chunk Mfloat64 ∣ i
      · cases o with
        | none =>
            simp only [MemA.store_init_data, H, ↓reduceIte,
              Option.some.injEq] at STORE
            exact UNCHANGED STORE.symm
        | some q =>
            simp only [MemA.store_init_data, H, ↓reduceIte,
              Option.some.injEq] at STORE
            exact POINTS _ q STORE.symm
      · simp [MemA.store_init_data, H] at STORE
  | Init_space z =>
      cases o with
      | none =>
          simp only [MemA.store_init_data, Option.some.injEq] at STORE
          exact UNCHANGED STORE.symm
      | some q =>
          simp only [MemA.store_init_data, Option.some.injEq] at STORE
          exact POINTS _ q STORE.symm
  | Init_addrof symb ofs =>
      cases Hfind : (CEnv.load_genvenv sk).id2blk
          (Clightdefs.string_of_ident symb) with
      | none => simp [MemA.store_init_data, Hfind] at STORE
      | some b0 =>
          by_cases H : align_chunk Mptr ∣ i
          · cases o with
            | none =>
                simp only [MemA.store_init_data, Hfind, H, ↓reduceIte,
                  Option.some.injEq] at STORE
                exact UNCHANGED STORE.symm
            | some q =>
                simp only [MemA.store_init_data, Hfind, H, ↓reduceIte,
                  Option.some.injEq] at STORE
                exact POINTS _ q STORE.symm
          · simp [MemA.store_init_data, Hfind, H] at STORE

@[rocq_alias store_init_data_list_diff_blk]
theorem store_init_data_list_diff_blk (sk : GEnv.t.{0}) (b b' : block)
    (i : _root_.Int) (l : List init_data) (c1 c2 : __pointstoRA)
    (o : Option Iris.Std.Qp) (DIF : b ≠ b')
    (MS : MemA.store_init_data_list sk c1 b i o l = some c2) :
    ∀ z, c1 b' z = c2 b' z := by
  induction l generalizing c1 c2 i with
  | nil =>
      simp only [MemA.store_init_data_list, Option.some.injEq] at MS
      subst c2
      intro
      rfl
  | cons id l ih =>
      simp only [MemA.store_init_data_list] at MS
      cases Hstore : MemA.store_init_data sk c1 b i o id with
      | none => simp [Hstore] at MS
      | some c =>
          simp only [Hstore, Option.bind_some] at MS
          intro z
          exact (store_init_data_diff_block_eq sk b b' i id c1 c o DIF
            Hstore z).trans
              (ih (i + init_data_size id) c c2 MS z)

private theorem init_data_to_memval_length (sk : GEnv.t.{0})
    (id : init_data) (mvs : List memval)
    (BYTE : init_data_to_memval sk id = some mvs) :
    _root_.Int.ofNat mvs.length = init_data_size id := by
  cases id with
  | Init_int8 n =>
      simp only [init_data_to_memval, Option.some.injEq] at BYTE
      subst mvs
      simp [encode_val_length, size_chunk_nat, size_chunk, init_data_size]
  | Init_int16 n =>
      simp only [init_data_to_memval, Option.some.injEq] at BYTE
      subst mvs
      simp [encode_val_length, size_chunk_nat, size_chunk, init_data_size]
  | Init_int32 n =>
      simp only [init_data_to_memval, Option.some.injEq] at BYTE
      subst mvs
      simp [encode_val_length, size_chunk_nat, size_chunk, init_data_size]
  | Init_int64 n =>
      simp only [init_data_to_memval, Option.some.injEq] at BYTE
      subst mvs
      simp [encode_val_length, size_chunk_nat, size_chunk, init_data_size]
  | Init_float32 f =>
      simp only [init_data_to_memval, Option.some.injEq] at BYTE
      subst mvs
      simp [encode_val_length, size_chunk_nat, size_chunk, init_data_size]
  | Init_float64 f =>
      simp only [init_data_to_memval, Option.some.injEq] at BYTE
      subst mvs
      simp [encode_val_length, size_chunk_nat, size_chunk, init_data_size]
  | Init_space z =>
      simp only [init_data_to_memval, Option.some.injEq] at BYTE
      subst mvs
      simp [init_data_size]
  | Init_addrof symb ofs =>
      simp only [init_data_to_memval] at BYTE
      split at BYTE
      next b' Hfind =>
        simp only [Option.some.injEq] at BYTE
        subst mvs
        simp [encode_val_length, size_chunk_nat, size_chunk, init_data_size,
          Mptr, Archi.ptr64]
      next Hfind => contradiction

private theorem store_init_data_some_eq (sk : GEnv.t.{0})
    (c1 c2 : __pointstoRA) (b : block) (i : _root_.Int)
    (q : Iris.Std.Qp) (id : init_data)
    (STORE : MemA.store_init_data sk c1 b i (some q) id = some c2) :
    ∃ mvs, init_data_to_memval sk id = some mvs ∧
      c2 = __points_to b i mvs q • c1 := by
  cases id with
  | Init_int8 n =>
      by_cases H : align_chunk Mint8unsigned ∣ i
      · simp only [MemA.store_init_data, H, ↓reduceIte,
          Option.some.injEq] at STORE
        exact ⟨_, rfl, STORE.symm⟩
      · simp [MemA.store_init_data, H] at STORE
  | Init_int16 n =>
      by_cases H : align_chunk Mint16unsigned ∣ i
      · simp only [MemA.store_init_data, H, ↓reduceIte,
          Option.some.injEq] at STORE
        exact ⟨_, rfl, STORE.symm⟩
      · simp [MemA.store_init_data, H] at STORE
  | Init_int32 n =>
      by_cases H : align_chunk Mint32 ∣ i
      · simp only [MemA.store_init_data, H, ↓reduceIte,
          Option.some.injEq] at STORE
        exact ⟨_, rfl, STORE.symm⟩
      · simp [MemA.store_init_data, H] at STORE
  | Init_int64 n =>
      by_cases H : align_chunk Mint64 ∣ i
      · simp only [MemA.store_init_data, H, ↓reduceIte,
          Option.some.injEq] at STORE
        exact ⟨_, rfl, STORE.symm⟩
      · simp [MemA.store_init_data, H] at STORE
  | Init_float32 f =>
      by_cases H : align_chunk Mfloat32 ∣ i
      · simp only [MemA.store_init_data, H, ↓reduceIte,
          Option.some.injEq] at STORE
        exact ⟨_, rfl, STORE.symm⟩
      · simp [MemA.store_init_data, H] at STORE
  | Init_float64 f =>
      by_cases H : align_chunk Mfloat64 ∣ i
      · simp only [MemA.store_init_data, H, ↓reduceIte,
          Option.some.injEq] at STORE
        exact ⟨_, rfl, STORE.symm⟩
      · simp [MemA.store_init_data, H] at STORE
  | Init_space z =>
      simp only [MemA.store_init_data, Option.some.injEq] at STORE
      exact ⟨_, rfl, STORE.symm⟩
  | Init_addrof symb ofs =>
      cases Hfind : (CEnv.load_genvenv sk).id2blk
          (Clightdefs.string_of_ident symb) with
      | none => simp [MemA.store_init_data, Hfind] at STORE
      | some b' =>
          by_cases H : align_chunk Mptr ∣ i
          · simp only [MemA.store_init_data, Hfind, H, ↓reduceIte,
              Option.some.injEq] at STORE
            exact ⟨_, by simp [init_data_to_memval, Hfind], STORE.symm⟩
          · simp [MemA.store_init_data, Hfind, H] at STORE

private theorem points_to_lookup_nat (b : block) (i : _root_.Int)
    (mvs : List memval) (q : Iris.Std.Qp) (idx : Nat) (mv : memval)
    (FIND : mvs[idx]? = some mv) :
    __points_to b i mvs q b (i + _root_.Int.ofNat idx) =
      some (DFracAgree.Frac.mk q mv) := by
  have Hidx : idx < mvs.length := by
    by_contra H
    simp [H] at FIND
  have Hnonneg : 0 ≤ _root_.Int.ofNat idx := by
    rw [Int.ofNat_eq_natCast]
    exact Int.natCast_nonneg idx
  have Hlt : _root_.Int.ofNat idx <
      _root_.Int.ofNat mvs.length := by
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
    exact Int.ofNat_lt.mpr Hidx
  unfold __points_to
  rw [if_pos]
  · have Hto : (i + _root_.Int.ofNat idx - i).toNat = idx := by
      rw [show i + _root_.Int.ofNat idx - i =
        _root_.Int.ofNat idx by omega]
      simp [Int.ofNat_eq_natCast]
    rw [Hto, FIND]
  · constructor
    · rfl
    · constructor <;> omega

private theorem init_data_list_to_memval_list_cons (sk : GEnv.t.{0})
    (id : init_data) (l : List init_data) :
    init_data_list_to_memval_list sk (id :: l) =
      (init_data_to_memval sk id).bind fun h =>
        (init_data_list_to_memval_list sk l).map fun t => h ++ t := by
  unfold init_data_list_to_memval_list
  simp only [List.map_cons]
  cases Hhead : init_data_to_memval sk id with
  | none => simp [option_list_map, Hhead]
  | some h =>
      cases Htail : option_list_map (List.map (init_data_to_memval sk) l) with
      | none => simp [option_list_map, Hhead, Htail]
      | some t => simp [option_list_map, Hhead, Htail]

private theorem store_init_data_list_content_aux (sk : GEnv.t.{0})
    (b : block) (q : Iris.Std.Qp) (l : List init_data) (c2 res : __pointstoRA)
    (i : _root_.Int)
    (MS : MemA.store_init_data_list sk res b i (some q) l = some c2)
    (R : 0 ≤ i)
    (RES : ∀ ofs, i ≤ ofs → res b ofs = Iris.Discrete.CMRA.unit) :
    ∃ mvl, init_data_list_to_memval_list sk l = some mvl ∧
      (∀ ofs, 0 ≤ ofs → ofs < i → res b ofs = c2 b ofs) ∧
      ∀ idx mv, mvl[idx]? = some mv →
        c2 b (i + _root_.Int.ofNat idx) =
          some (DFracAgree.Frac.mk q mv) := by
  induction l generalizing c2 res i with
  | nil =>
      simp only [MemA.store_init_data_list, Option.some.injEq] at MS
      subst c2
      refine ⟨[], rfl, ?_, ?_⟩
      · intros
        rfl
      · intro idx mv FIND
        simp at FIND
  | cons id l ih =>
      simp only [MemA.store_init_data_list] at MS
      cases Hstore : MemA.store_init_data sk res b i (some q) id with
      | none => simp [Hstore] at MS
      | some c1 =>
          simp only [Hstore, Option.bind_some] at MS
          obtain ⟨h, BYTEH, HC1⟩ :=
            store_init_data_some_eq sk res c1 b i q id Hstore
          have Hlen := init_data_to_memval_length sk id h BYTEH
          have Hsize := init_data_size_pos id
          have Hfresh : ∀ ofs, i + init_data_size id ≤ ofs →
              c1 b ofs = Iris.Discrete.CMRA.unit := by
            intro ofs Hofs
            rw [HC1, discreteFunLookupOp, discreteFunLookupOp]
            rw [points_to_outbound b i h q ofs (by
              rw [Hlen]
              omega)]
            rw [Iris.Discrete.CMRA.unit_left_id, RES ofs (by omega)]
          obtain ⟨t, BYTET, Hbefore, Hcontent⟩ :=
            ih c2 c1 (i + init_data_size id) MS (by omega) Hfresh
          refine ⟨h ++ t, ?_, ?_, ?_⟩
          · rw [init_data_list_to_memval_list_cons, BYTEH, BYTET]
            rfl
          · intro ofs Hofs0 Hofsi
            calc
              res b ofs = c1 b ofs := by
                rw [HC1, discreteFunLookupOp, discreteFunLookupOp]
                rw [points_to_outbound b i h q ofs (by
                  rw [Hlen]
                  omega), Iris.Discrete.CMRA.unit_left_id]
              _ = c2 b ofs := Hbefore ofs Hofs0 (by omega)
          · intro idx mv FIND
            by_cases Hidx : idx < h.length
            · have FINDH : h[idx]? = some mv := by
                rw [List.getElem?_append_left Hidx] at FIND
                exact FIND
              have Hidx' : _root_.Int.ofNat idx < init_data_size id := by
                rw [← Hlen, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
                exact Int.ofNat_lt.mpr Hidx
              have Hidx0 : 0 ≤ _root_.Int.ofNat idx := by
                rw [Int.ofNat_eq_natCast]
                exact Int.natCast_nonneg idx
              rw [← Hbefore (i + _root_.Int.ofNat idx) (by omega) (by omega)]
              rw [HC1, discreteFunLookupOp, discreteFunLookupOp,
                points_to_lookup_nat b i h q idx mv FINDH,
                RES (i + _root_.Int.ofNat idx) (by omega),
                Iris.Discrete.CMRA.unit_right_id]
            · have Hle : h.length ≤ idx := Nat.le_of_not_gt Hidx
              have FINDT : t[idx - h.length]? = some mv := by
                rw [List.getElem?_append_right Hle] at FIND
                exact FIND
              have HC := Hcontent (idx - h.length) mv FINDT
              have HEQ :
                  (i + init_data_size id) +
                      _root_.Int.ofNat (idx - h.length) =
                    i + _root_.Int.ofNat idx := by
                rw [← Hlen]
                simp only [Int.ofNat_eq_natCast]
                rw [Int.natCast_sub Hle]
                omega
              rw [HEQ] at HC
              exact HC

@[rocq_alias store_init_data_list_content]
theorem store_init_data_list_content (sk : GEnv.t.{0}) (b : block)
    (q : Iris.Std.Qp) (l : List init_data) (c2 : __pointstoRA)
    (MS : MemA.store_init_data_list sk (Iris.Discrete.CMRA.unit : __pointstoRA)
      b 0 (some q) l = some c2) :
    ∃ mvl, init_data_list_to_memval_list sk l = some mvl ∧
      ∀ ofs mv, 0 ≤ ofs → mvl[ofs.toNat]? = some mv →
        c2 b ofs = some (DFracAgree.Frac.mk q mv) := by
  obtain ⟨mvl, BYTE, _, CONTENT⟩ :=
    store_init_data_list_content_aux sk b q l c2
      (Iris.Discrete.CMRA.unit : __pointstoRA) 0 MS (by omega) (by
        intro ofs Hofs
        rfl)
  refine ⟨mvl, BYTE, ?_⟩
  intro ofs mv R FIND
  have HEQ : _root_.Int.ofNat ofs.toNat = ofs :=
    Int.toNat_of_nonneg R
  have HC := CONTENT ofs.toNat mv FIND
  rw [zero_add] at HC
  change c2 b (_root_.Int.ofNat ofs.toNat) =
    some (DFracAgree.Frac.mk q mv) at HC
  rw [HEQ] at HC
  exact HC

private theorem mem_store_content_inside (chunk : memory_chunk)
    (m : ClightPlus.mem) (b : block) (i : _root_.Int) (v : val)
    (m' : ClightPlus.mem)
    (STORE : Mem.store chunk m b i v = some m')
    (idx : Nat) (mv : memval)
    (FIND : (encode_val chunk v)[idx]? = some mv) :
    ZMap.get (i + _root_.Int.ofNat idx)
      (PMap.get b m'.mem_contents) = mv := by
  have Hidx : idx < (encode_val chunk v).length := by
    by_contra H
    simp [H] at FIND
  have Hidx0 : 0 ≤ _root_.Int.ofNat idx := by
    rw [Int.ofNat_eq_natCast]
    exact Int.natCast_nonneg idx
  have Hidxlt : _root_.Int.ofNat idx <
      _root_.Int.ofNat (encode_val chunk v).length := by
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
    exact Int.ofNat_lt.mpr Hidx
  unfold Mem.store at STORE
  split at STORE
  · simp only [Option.some.injEq] at STORE
    subst m'
    unfold Mem.storeMem Mem.storeContents
    rw [PMap.gss]
    apply setN_inside
    · constructor <;> omega
    · have HEQ :
          (i + _root_.Int.ofNat idx - i).toNat = idx := by
        rw [show i + _root_.Int.ofNat idx - i =
          _root_.Int.ofNat idx by omega]
        simp [Int.ofNat_eq_natCast]
      rw [HEQ]
      exact FIND
  · contradiction

private theorem mem_store_content_outside (chunk : memory_chunk)
    (m : ClightPlus.mem) (b : block) (i : _root_.Int) (v : val)
    (m' : ClightPlus.mem)
    (STORE : Mem.store chunk m b i v = some m')
    (ofs : _root_.Int)
    (OUT : ofs < i ∨ i + size_chunk chunk ≤ ofs) :
    ZMap.get ofs (PMap.get b m'.mem_contents) =
      ZMap.get ofs (PMap.get b m.mem_contents) := by
  unfold Mem.store at STORE
  split at STORE
  · simp only [Option.some.injEq] at STORE
    subst m'
    unfold Mem.storeMem Mem.storeContents
    rw [PMap.gss]
    apply Mem.setN_outside
    rw [encode_val_length, ← size_chunk_conv]
    exact OUT
  · contradiction

private theorem store_init_data_memval_exists (sk : GEnv.t.{0})
    (m : ClightPlus.mem) (b : block) (i : _root_.Int) (id : init_data)
    (m' : ClightPlus.mem)
    (STORE : MemI.store_init_data sk m b i id = some m') :
    ∃ h, init_data_to_memval sk id = some h := by
  cases id with
  | Init_int8 n => exact ⟨_, rfl⟩
  | Init_int16 n => exact ⟨_, rfl⟩
  | Init_int32 n => exact ⟨_, rfl⟩
  | Init_int64 n => exact ⟨_, rfl⟩
  | Init_float32 f => exact ⟨_, rfl⟩
  | Init_float64 f => exact ⟨_, rfl⟩
  | Init_space z => exact ⟨_, rfl⟩
  | Init_addrof symb ofs =>
      simp only [MemI.store_init_data] at STORE
      split at STORE
      next b' Hfind =>
        exact ⟨encode_val Mptr (Vptr (Pos.of_succ_nat b') ofs),
          by simp [init_data_to_memval, Hfind]⟩
      next Hfind => contradiction

private theorem store_init_data_content_inside (sk : GEnv.t.{0})
    (m : ClightPlus.mem) (b : block) (i : _root_.Int) (id : init_data)
    (m' : ClightPlus.mem) (h : List memval)
    (STORE : MemI.store_init_data sk m b i id = some m')
    (BYTE : init_data_to_memval sk id = some h)
    (ZERO : ∀ ofs, i ≤ ofs → ofs < i + init_data_size id →
      ZMap.get ofs (PMap.get b m.mem_contents) = memval.Byte Byte.zero)
    (idx : Nat) (mv : memval) (FIND : h[idx]? = some mv) :
    ZMap.get (i + _root_.Int.ofNat idx)
      (PMap.get b m'.mem_contents) = mv := by
  cases id with
  | Init_int8 n =>
      simp only [init_data_to_memval, Option.some.injEq] at BYTE
      subst h
      exact mem_store_content_inside Mint8unsigned m b i (Vint n) m'
        STORE idx mv FIND
  | Init_int16 n =>
      simp only [init_data_to_memval, Option.some.injEq] at BYTE
      subst h
      exact mem_store_content_inside Mint16unsigned m b i (Vint n) m'
        STORE idx mv FIND
  | Init_int32 n =>
      simp only [init_data_to_memval, Option.some.injEq] at BYTE
      subst h
      exact mem_store_content_inside Mint32 m b i (Vint n) m'
        STORE idx mv FIND
  | Init_int64 n =>
      simp only [init_data_to_memval, Option.some.injEq] at BYTE
      subst h
      exact mem_store_content_inside Mint64 m b i (Vlong n) m'
        STORE idx mv FIND
  | Init_float32 f =>
      simp only [init_data_to_memval, Option.some.injEq] at BYTE
      subst h
      exact mem_store_content_inside Mfloat32 m b i (Vsingle f) m'
        STORE idx mv FIND
  | Init_float64 f =>
      simp only [init_data_to_memval, Option.some.injEq] at BYTE
      subst h
      exact mem_store_content_inside Mfloat64 m b i (Vfloat f) m'
        STORE idx mv FIND
  | Init_space z =>
      have Hidx : idx < h.length := by
        by_contra H
        simp [H] at FIND
      have Hlen := init_data_to_memval_length sk (Init_space z) h BYTE
      have Hidx0 : 0 ≤ _root_.Int.ofNat idx := by
        rw [Int.ofNat_eq_natCast]
        exact Int.natCast_nonneg idx
      have Hidxlt : _root_.Int.ofNat idx < init_data_size (Init_space z) := by
        rw [← Hlen, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
        exact Int.ofNat_lt.mpr Hidx
      simp only [MemI.store_init_data, Option.some.injEq] at STORE
      subst m'
      simp only [init_data_to_memval, Option.some.injEq] at BYTE
      subst h
      have Hidx' : idx < z.toNat := by simpa using! Hidx
      rw [repeat_nth_some (memval.Byte Byte.zero) z.toNat idx Hidx'] at FIND
      simp only [Option.some.injEq] at FIND
      subst mv
      exact ZERO (i + _root_.Int.ofNat idx) (by omega) (by omega)
  | Init_addrof symb ofs =>
      simp only [init_data_to_memval] at BYTE
      simp only [MemI.store_init_data] at STORE
      split at STORE
      next b' Hfind =>
        simp only [Hfind, Option.some.injEq] at BYTE
        subst h
        exact mem_store_content_inside Mptr m b i
          (Vptr (Pos.of_succ_nat b') ofs) m' STORE idx mv FIND
      next Hfind => contradiction

private theorem store_init_data_content_outside (sk : GEnv.t.{0})
    (m : ClightPlus.mem) (b : block) (i : _root_.Int) (id : init_data)
    (m' : ClightPlus.mem)
    (STORE : MemI.store_init_data sk m b i id = some m')
    (ofs : _root_.Int)
    (OUT : ofs < i ∨ i + init_data_size id ≤ ofs) :
    ZMap.get ofs (PMap.get b m'.mem_contents) =
      ZMap.get ofs (PMap.get b m.mem_contents) := by
  cases id with
  | Init_int8 n =>
      apply mem_store_content_outside Mint8unsigned m b i (Vint n) m' STORE ofs
      simpa [init_data_size, size_chunk] using! OUT
  | Init_int16 n =>
      apply mem_store_content_outside Mint16unsigned m b i (Vint n) m' STORE ofs
      simpa [init_data_size, size_chunk] using! OUT
  | Init_int32 n =>
      apply mem_store_content_outside Mint32 m b i (Vint n) m' STORE ofs
      simpa [init_data_size, size_chunk] using! OUT
  | Init_int64 n =>
      apply mem_store_content_outside Mint64 m b i (Vlong n) m' STORE ofs
      simpa [init_data_size, size_chunk] using! OUT
  | Init_float32 f =>
      apply mem_store_content_outside Mfloat32 m b i (Vsingle f) m' STORE ofs
      simpa [init_data_size, size_chunk] using! OUT
  | Init_float64 f =>
      apply mem_store_content_outside Mfloat64 m b i (Vfloat f) m' STORE ofs
      simpa [init_data_size, size_chunk] using! OUT
  | Init_space z =>
      simp only [MemI.store_init_data, Option.some.injEq] at STORE
      subst m'
      rfl
  | Init_addrof symb ptrofs =>
      simp only [MemI.store_init_data] at STORE
      split at STORE
      next b' Hfind =>
        apply mem_store_content_outside Mptr m b i
          (Vptr (Pos.of_succ_nat b') ptrofs) m' STORE ofs
        simpa [init_data_size, size_chunk, Mptr, Archi.ptr64] using! OUT
      next Hfind => contradiction

private theorem store_init_data_list_content_before (sk : GEnv.t.{0})
    (m : ClightPlus.mem) (b : block) (i : _root_.Int)
    (l : List init_data) (m' : ClightPlus.mem)
    (STORE : MemI.store_init_data_list sk m b i l = some m')
    (ofs : _root_.Int) (BEFORE : ofs < i) :
    ZMap.get ofs (PMap.get b m'.mem_contents) =
      ZMap.get ofs (PMap.get b m.mem_contents) := by
  induction l generalizing m m' i with
  | nil =>
      simp only [MemI.store_init_data_list, Option.some.injEq] at STORE
      subst m'
      rfl
  | cons id l ih =>
      simp only [MemI.store_init_data_list] at STORE
      cases Hstore : MemI.store_init_data sk m b i id with
      | none => simp [Hstore] at STORE
      | some m1 =>
          simp only [Hstore, Option.bind_some] at STORE
          have Htail := ih m1 (i + init_data_size id) m' STORE
            (by have Hsize := init_data_size_pos id; omega)
          have Hhead := store_init_data_content_outside sk m b i id m1
            Hstore ofs (Or.inl BEFORE)
          exact Htail.trans Hhead

private theorem store_init_data_list_mem_content_aux (sk : GEnv.t.{0})
    (b : block) (l : List init_data) (m m' : ClightPlus.mem)
    (i : _root_.Int) (mvl : List memval)
    (STORE : MemI.store_init_data_list sk m b i l = some m')
    (BYTE : init_data_list_to_memval_list sk l = some mvl)
    (ZERO : ∀ ofs, i ≤ ofs →
      ofs < i + init_data_list_size l →
      ZMap.get ofs (PMap.get b m.mem_contents) = memval.Byte Byte.zero) :
    ∀ idx mv, mvl[idx]? = some mv →
      ZMap.get (i + _root_.Int.ofNat idx)
        (PMap.get b m'.mem_contents) = mv := by
  induction l generalizing m m' i mvl with
  | nil =>
      simp only [init_data_list_to_memval_list, List.map_nil,
        option_list_map, Option.map_some, Option.some.injEq] at BYTE
      subst mvl
      intro idx mv FIND
      simp at FIND
  | cons id l ih =>
      simp only [MemI.store_init_data_list] at STORE
      cases Hstore : MemI.store_init_data sk m b i id with
      | none => simp [Hstore] at STORE
      | some m1 =>
          simp only [Hstore, Option.bind_some] at STORE
          obtain ⟨h, BYTEH⟩ :=
            store_init_data_memval_exists sk m b i id m1 Hstore
          cases BYTET : init_data_list_to_memval_list sk l with
          | none =>
              rw [init_data_list_to_memval_list_cons, BYTEH, BYTET] at BYTE
              contradiction
          | some t =>
              rw [init_data_list_to_memval_list_cons, BYTEH, BYTET] at BYTE
              simp only [Option.bind_some, Option.map_some,
                Option.some.injEq] at BYTE
              subst mvl
              have Hlen := init_data_to_memval_length sk id h BYTEH
              have Hsize := init_data_size_pos id
              have Htailsize := init_data_list_size_pos l
              have HzeroTail : ∀ ofs, i + init_data_size id ≤ ofs →
                  ofs < (i + init_data_size id) + init_data_list_size l →
                  ZMap.get ofs (PMap.get b m1.mem_contents) =
                    memval.Byte Byte.zero := by
                intro ofs Hlo Hhi
                calc
                  ZMap.get ofs (PMap.get b m1.mem_contents) =
                      ZMap.get ofs (PMap.get b m.mem_contents) :=
                    store_init_data_content_outside sk m b i id m1 Hstore
                      ofs (Or.inr Hlo)
                  _ = memval.Byte Byte.zero := ZERO ofs (by omega) (by
                    simp only [init_data_list_size]
                    omega)
              have Htail := ih m1 m' (i + init_data_size id) t STORE
                BYTET HzeroTail
              intro idx mv FIND
              by_cases Hidx : idx < h.length
              · have FINDH : h[idx]? = some mv := by
                  rw [List.getElem?_append_left Hidx] at FIND
                  exact FIND
                have Hidx0 : 0 ≤ _root_.Int.ofNat idx := by
                  rw [Int.ofNat_eq_natCast]
                  exact Int.natCast_nonneg idx
                have Hidxlt :
                    _root_.Int.ofNat idx < init_data_size id := by
                  rw [← Hlen, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
                  exact Int.ofNat_lt.mpr Hidx
                have HzeroHead : ∀ ofs, i ≤ ofs →
                    ofs < i + init_data_size id →
                    ZMap.get ofs (PMap.get b m.mem_contents) =
                      memval.Byte Byte.zero := by
                  intro ofs Hlo Hhi
                  apply ZERO ofs Hlo
                  simp only [init_data_list_size]
                  omega
                have Hhead := store_init_data_content_inside sk m b i id m1
                  h Hstore BYTEH HzeroHead idx mv FINDH
                have Hbefore := store_init_data_list_content_before sk m1 b
                  (i + init_data_size id) l m' STORE
                  (i + _root_.Int.ofNat idx) (by omega)
                exact Hbefore.trans Hhead
              · have Hle : h.length ≤ idx := Nat.le_of_not_gt Hidx
                have FINDT : t[idx - h.length]? = some mv := by
                  rw [List.getElem?_append_right Hle] at FIND
                  exact FIND
                have HC := Htail (idx - h.length) mv FINDT
                have HEQ :
                    (i + init_data_size id) +
                        _root_.Int.ofNat (idx - h.length) =
                      i + _root_.Int.ofNat idx := by
                  rw [← Hlen]
                  simp only [Int.ofNat_eq_natCast]
                  rw [Int.natCast_sub Hle]
                  omega
                rw [HEQ] at HC
                exact HC

private theorem readbytes_as_zero_content (m : ClightPlus.mem) (b : block)
    (p n ofs : _root_.Int) (ZERO : Genv.readbytes_as_zero m b p n)
    (Hlo : p ≤ ofs) (Hhi : ofs < p + n) :
    ZMap.get ofs (PMap.get b m.mem_contents) = memval.Byte Byte.zero := by
  have Hload := ZERO ofs 1 Hlo (by
    simp only [Int.ofNat_eq_natCast, Nat.cast_one]
    omega)
  unfold Mem.loadbytes at Hload
  split at Hload
  · simpa [Mem.getN] using! Hload
  · contradiction

@[rocq_alias alloc_gl_modified_content]
theorem alloc_gl_modified_content (sk : GEnv.t.{0})
    (mem : ClightPlus.mem) (v : globvar Ctypes.type)
    (m0 : ClightPlus.mem) (ofs : Nat) (mv : memval) (mvl : List memval)
    (AL : MemI.alloc_global sk mem (Gvar v) = some m0)
    (BYTE : init_data_list_to_memval_list sk v.gvar_init = some mvl)
    (FIND : mvl[ofs]? = some mv) :
    ZMap.get (_root_.Int.ofNat ofs)
      (PMap.get mem.nextblock m0.mem_contents) = mv := by
  simp only [MemI.alloc_global] at AL
  rcases Halloc : Mem.alloc mem 0 (init_data_list_size v.gvar_init) with
    ⟨m1, b⟩
  rw [Halloc] at AL
  have HB : mem.nextblock = b := by
    simpa [Mem.alloc] using! congrArg Prod.snd Halloc
  cases Hzeros : store_zeros m1 b 0
      (init_data_list_size v.gvar_init) with
  | none => simp [Hzeros] at AL
  | some m2 =>
      simp only [Hzeros, Option.bind_some] at AL
      cases Hlist : MemI.store_init_data_list sk m2 b 0 v.gvar_init with
      | none => simp [Hlist] at AL
      | some m3 =>
          simp only [Hlist, Option.bind_some] at AL
          have Hzero := Genv.store_zeros_loadbytes m1 b 0
            (init_data_list_size v.gvar_init) m2 Hzeros
          have Hzero' : ∀ ofs, 0 ≤ ofs →
              ofs < 0 + init_data_list_size v.gvar_init →
              ZMap.get ofs (PMap.get b m2.mem_contents) =
                memval.Byte Byte.zero := by
            intro i Hlo Hhi
            exact readbytes_as_zero_content m2 b 0
              (init_data_list_size v.gvar_init) i Hzero Hlo (by omega)
          have HC := store_init_data_list_mem_content_aux sk b
            v.gvar_init m2 m3 0 mvl Hlist BYTE Hzero' ofs mv FIND
          unfold Mem.drop_perm at AL
          split at AL
          next HP =>
            simp only [Option.some.injEq] at AL
            subst m0
            rw [HB]
            change ZMap.get (_root_.Int.ofNat ofs)
              (PMap.get b m3.mem_contents) = mv
            simpa using! HC
          next HP => contradiction

@[rocq_alias decode_init_len]
theorem decode_init_len (sk : GEnv.t.{0}) (l : List init_data)
    (mvl : List memval)
    (BYTE : init_data_list_to_memval_list sk l = some mvl) :
    mvl.length = (init_data_list_size l).toNat := by
  induction l generalizing mvl with
  | nil =>
      simp only [init_data_list_to_memval_list, List.map_nil,
        option_list_map, Option.map_some, Option.some.injEq] at BYTE
      subst mvl
      rfl
  | cons id l ih =>
      cases BYTEH : init_data_to_memval sk id with
      | none =>
          rw [init_data_list_to_memval_list_cons, BYTEH] at BYTE
          contradiction
      | some h =>
          cases BYTET : init_data_list_to_memval_list sk l with
          | none =>
              rw [init_data_list_to_memval_list_cons, BYTEH, BYTET] at BYTE
              contradiction
          | some t =>
              rw [init_data_list_to_memval_list_cons, BYTEH, BYTET] at BYTE
              simp only [Option.bind_some, Option.map_some,
                Option.some.injEq] at BYTE
              subst mvl
              have HHint := init_data_to_memval_length sk id h BYTEH
              have Hsize := init_data_size_pos id
              have Htailsize := init_data_list_size_pos l
              have HH : h.length = (init_data_size id).toNat := by
                apply Int.ofNat_inj.mp
                rw [Int.toNat_of_nonneg Hsize]
                exact HHint
              rw [List.length_append, HH, ih t BYTET]
              simp only [init_data_list_size,
                Int.toNat_add Hsize Htailsize]

private theorem init_fail_iff_aux (sk l : GEnv.t.{0})
    (res : __pointstoRA × __allocatedRA × _blocksizeRA)
    (b : block) (mem : ClightPlus.mem) (HB : b = mem.nextblock) :
    MemA.alloc_globals sk res b l = none ↔
      MemI.alloc_globals sk mem l = none := by
  induction l generalizing res b mem with
  | nil => simp [MemA.alloc_globals, MemI.alloc_globals]
  | cons hd l ih =>
      rcases hd with ⟨name, raw⟩
      cases Hcast : Any.downcast
          (T := globdef Clight.fundef Ctypes.type) raw with
      | none =>
          let res' : __pointstoRA × __allocatedRA × _blocksizeRA :=
            (res.1, res.2.1, res.2.2 • pending_size b)
          rcases Halloc : Mem.alloc mem 0 0 with ⟨mem', b'⟩
          have Hnext := alloc_nextblock mem 0 0 mem' b' Halloc
          have Hrec := ih res' b.succ mem' (by
            rw [Hnext, HB])
          simpa [MemA.alloc_globals, MemI.alloc_globals, Hcast, Halloc,
            res', pending_size] using! Hrec
      | some gd =>
          have Hiff : MemI.alloc_global sk mem gd = none ↔
              MemA.alloc_global sk res b gd = none := by
            simpa [HB] using! alloc_gl_iff sk mem gd res
          cases HA : MemA.alloc_global sk res b gd with
          | none =>
              have HI : MemI.alloc_global sk mem gd = none := Hiff.mpr HA
              simp [MemA.alloc_globals, MemI.alloc_globals, Hcast, HA, HI]
          | some res' =>
              cases HI : MemI.alloc_global sk mem gd with
              | none =>
                  have Hcontra := Hiff.mp HI
                  rw [HA] at Hcontra
                  contradiction
              | some mem' =>
                  have Hnext := alloc_gl_nextblock sk mem gd mem' HI
                  have Hrec := ih res' b.succ mem' (by
                    rw [Hnext, HB])
                  simpa [MemA.alloc_globals, MemI.alloc_globals, Hcast,
                    HA, HI] using! Hrec

@[rocq_alias init_fail_iff]
theorem init_fail_iff (sk : GEnv.t.{0}) :
    MemA.alloc_globals sk
        ((Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit) :
          __pointstoRA × __allocatedRA × _blocksizeRA)
        Pos.P1 sk = none ↔
      MemI.load_mem sk = none := by
  unfold MemI.load_mem
  exact init_fail_iff_aux sk sk
    ((Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit) :
      __pointstoRA × __allocatedRA × _blocksizeRA)
    Pos.P1 Mem.empty rfl

private theorem points_to_content_raw (b : block) (i : _root_.Int)
    (mvs0 mvs1 : List memval) (q : Iris.Std.Qp) :
    __points_to b i (mvs0 ++ mvs1) q =
      __points_to b i mvs0 q •
        __points_to b (i + _root_.Int.ofNat mvs0.length) mvs1 q := by
  have H := congrArg
    (fun x : memUR => Iris.Discrete.View.frag x.1.1.1)
    (_points_to_content b i mvs0 mvs1 q)
  simpa [_points_to, Iris.Discrete.CMRA.op, Iris.Discrete.View.op, Iris.Discrete.Auth.frag, Iris.Discrete.View.Frag]
    using! H

private theorem store_init_data_list_some_q_eq (sk : GEnv.t.{0})
    (c1 c2 : __pointstoRA) (b : block) (i : _root_.Int)
    (q : Iris.Std.Qp) (l : List init_data) (mvl : List memval)
    (STORE : MemA.store_init_data_list sk c1 b i (some q) l = some c2)
    (BYTE : init_data_list_to_memval_list sk l = some mvl) :
    c2 = __points_to b i mvl q • c1 := by
  induction l generalizing c1 c2 i mvl with
  | nil =>
      simp only [MemA.store_init_data_list, Option.some.injEq] at STORE
      simp [init_data_list_to_memval_list, option_list_map] at BYTE
      subst c2
      subst mvl
      rw [points_to_nil, Iris.Discrete.CMRA.unit_left_id]
  | cons id l ih =>
      simp only [MemA.store_init_data_list] at STORE
      cases Hstore : MemA.store_init_data sk c1 b i (some q) id with
      | none => simp [Hstore] at STORE
      | some c =>
          simp only [Hstore, Option.bind_some] at STORE
          obtain ⟨h, BYTEH, HC⟩ :=
            store_init_data_some_eq sk c1 c b i q id Hstore
          cases BYTET : init_data_list_to_memval_list sk l with
          | none =>
              rw [init_data_list_to_memval_list_cons, BYTEH, BYTET] at BYTE
              contradiction
          | some t =>
              rw [init_data_list_to_memval_list_cons, BYTEH, BYTET] at BYTE
              simp only [Option.bind_some, Option.map_some,
                Option.some.injEq] at BYTE
              subst mvl
              have Htail := ih c c2 (i + init_data_size id) t STORE BYTET
              have Hlen := init_data_to_memval_length sk id h BYTEH
              have Hconcat := points_to_content_raw b i h t q
              rw [Hlen] at Hconcat
              calc
                c2 = __points_to b (i + init_data_size id) t q • c := Htail
                _ = (__points_to b i h q •
                      __points_to b (i + init_data_size id) t q) • c1 := by
                    rw [HC]
                    calc
                      __points_to b (i + init_data_size id) t q •
                          (__points_to b i h q • c1) =
                          (__points_to b (i + init_data_size id) t q •
                            __points_to b i h q) • c1 := Iris.Discrete.CMRA.assoc
                      _ = (__points_to b i h q •
                            __points_to b (i + init_data_size id) t q) • c1 :=
                          congrArg (fun r : __pointstoRA => r • c1)
                            (Iris.Discrete.CMRA.comm :
                              __points_to b (i + init_data_size id) t q •
                                  __points_to b i h q =
                                __points_to b i h q •
                                  __points_to b
                                    (i + init_data_size id) t q)
                _ = __points_to b i (h ++ t) q • c1 :=
                    congrArg (fun r : __pointstoRA => r • c1) Hconcat |>.symm

private theorem genv_points_to_cons_eq (genv : GEnv.t.{0})
    (m : metadata) (b : block) (q : Iris.Std.Qp) (i : _root_.Int)
    (id : init_data) (l : List init_data) (h : List memval)
    (BYTE : init_data_to_memval genv id = some h) :
    (genv_points_to genv m b q i (id :: l) : iProp «Σ») =
      iprop(points_to (Vptr b (Ptrofs.repr i)) m h q ∗
        genv_points_to genv m b q (i + init_data_size id) l) := by
  cases id with
  | Init_int8 n =>
      simp only [init_data_to_memval, Option.some.injEq] at BYTE
      subst h
      rfl
  | Init_int16 n =>
      simp only [init_data_to_memval, Option.some.injEq] at BYTE
      subst h
      rfl
  | Init_int32 n =>
      simp only [init_data_to_memval, Option.some.injEq] at BYTE
      subst h
      rfl
  | Init_int64 n =>
      simp only [init_data_to_memval, Option.some.injEq] at BYTE
      subst h
      rfl
  | Init_float32 f =>
      simp only [init_data_to_memval, Option.some.injEq] at BYTE
      subst h
      rfl
  | Init_float64 f =>
      simp only [init_data_to_memval, Option.some.injEq] at BYTE
      subst h
      rfl
  | Init_space z =>
      simp only [init_data_to_memval, Option.some.injEq] at BYTE
      subst h
      rfl
  | Init_addrof symb ofs =>
      simp only [init_data_to_memval] at BYTE
      split at BYTE
      next b' Hfind =>
        simp only [Option.some.injEq] at BYTE
        subst h
        simp [genv_points_to, Hfind]
      next Hfind => contradiction

private theorem whole_points_to_to_genv (genv : GEnv.t.{0})
    (m : metadata) (b : block) (q : Iris.Std.Qp) (i : _root_.Int)
    (l : List init_data) (mvl : List memval)
    (RAN0 : 0 ≤ i) (RAN : 0 ≤ m.sz ∧ m.sz ≤ Ptrofs.max_unsigned)
    (META1 : m.blk = some b)
    (META2 : m.sz = i + init_data_list_size l)
    (BYTE : init_data_list_to_memval_list genv l = some mvl) :
    ⊢@{iProp «Σ»} iprop(
      own (clightmemGS.clightmem_name «Σ»)
          (ULift.up (_has_size (some b) m.sz)) -∗
      own (clightmemGS.clightmem_name «Σ»)
          (ULift.up (_points_to b i mvl q)) -∗
      genv_points_to genv m b q i l) := by
  induction l generalizing i mvl with
  | nil =>
      iintro #SZ ALL
      iemp_intro
  | cons id l ih =>
      cases BYTEH : init_data_to_memval genv id with
      | none =>
          rw [init_data_list_to_memval_list_cons, BYTEH] at BYTE
          contradiction
      | some h =>
          cases BYTET : init_data_list_to_memval_list genv l with
          | none =>
              rw [init_data_list_to_memval_list_cons, BYTEH, BYTET] at BYTE
              contradiction
          | some t =>
              rw [init_data_list_to_memval_list_cons, BYTEH, BYTET] at BYTE
              simp only [Option.bind_some, Option.map_some,
                Option.some.injEq] at BYTE
              subst mvl
              have Hlen := init_data_to_memval_length genv id h BYTEH
              have Hsize := init_data_size_pos id
              have Htailsize := init_data_list_size_pos l
              have META2' :
                  m.sz = i + init_data_size id + init_data_list_size l := by
                simpa only [init_data_list_size, _root_.Int.add_assoc] using! META2
              have HSPLIT :
                  (ULift.up (_points_to b i (h ++ t) q) : ClightMemRA) =
                    ULift.up (_points_to b i h q) •
                      ULift.up (_points_to b
                        (i + init_data_size id) t q) := by
                apply ULift.ext
                rw [← Hlen]
                exact _points_to_content b i h t q
              iintro #SZ ALL
              ieval (rewrite [HSPLIT, own_op]) in ALL
              icases ALL with ⟨HEAD, TAIL⟩
              rw [genv_points_to_cons_eq genv m b q i id l h BYTEH]
              isplitl [HEAD]
              · iunfold points_to
                ieval (rewrite [Seal.sealing_eq])
                ieval (simp [META1])
                iexists Ptrofs.repr i
                isplitl [HEAD]
                · have Hrepr : Ptrofs.unsigned (Ptrofs.repr i) = i := by
                    apply Ptrofs.unsigned_repr
                    constructor
                    · exact RAN0
                    · omega
                  ieval (rewrite [Hrepr])
                  iexact HEAD
                · isplitl [SZ]
                  · iunfold _has_offset
                    ieval (rewrite [Seal.sealing_eq])
                    isplitl [SZ]
                    · ieval (rewrite [META1])
                      iexact SZ
                    · ipure_intro
                      exact ⟨META1.symm, rfl, RAN.2⟩
                  · ipure_intro
                    have Hrepr : Ptrofs.unsigned (Ptrofs.repr i) = i := by
                      apply Ptrofs.unsigned_repr
                      constructor
                      · exact RAN0
                      · omega
                    rw [Hrepr]
                    change i + _root_.Int.ofNat h.length ≤ m.sz
                    rw [Hlen, META2']
                    omega
              · iapply (ih (i + init_data_size id) t (by omega) (by
                  omega) BYTET)
                · iexact SZ
                · iexact TAIL

private def point_frag (r : __pointstoRA) : memUR :=
  ((((Iris.Discrete.Auth.frag r : _pointstoRA),
      (Iris.Discrete.CMRA.unit : _allocatedRA)),
    (Iris.Discrete.CMRA.unit : _blocksizeRA)),
  (Iris.Discrete.CMRA.unit : _blockaddressRA))

private theorem abstract_store_init_data_list_memval_exists
    (sk : GEnv.t.{0}) (c1 c2 : __pointstoRA) (b : block)
    (i : _root_.Int) (q : Iris.Std.Qp) (l : List init_data)
    (STORE : MemA.store_init_data_list sk c1 b i (some q) l = some c2) :
    ∃ mvl, init_data_list_to_memval_list sk l = some mvl := by
  induction l generalizing c1 c2 i with
  | nil => exact ⟨[], rfl⟩
  | cons id l ih =>
      simp only [MemA.store_init_data_list] at STORE
      cases Hstore : MemA.store_init_data sk c1 b i (some q) id with
      | none => simp [Hstore] at STORE
      | some c =>
          simp only [Hstore, Option.bind_some] at STORE
          obtain ⟨h, BYTEH, _⟩ :=
            store_init_data_some_eq sk c1 c b i q id Hstore
          obtain ⟨t, BYTET⟩ := ih c c2 (i + init_data_size id) STORE
          refine ⟨h ++ t, ?_⟩
          rw [init_data_list_to_memval_list_cons, BYTEH, BYTET]
          rfl

@[rocq_alias wf_satisfies_points_to]
theorem wf_satisfies_points_to (genv' : GEnv.t.{0}) (m : metadata)
    (b : block) (q : Iris.Std.Qp) (l : List init_data) (r : __pointstoRA)
    (i : _root_.Int) (RAN0 : 0 ≤ i)
    (RAN : 0 ≤ i + init_data_list_size l ∧
      i + init_data_list_size l ≤ Ptrofs.max_unsigned)
    (RES : MemA.store_init_data_list genv'
      (Iris.Discrete.CMRA.unit : __pointstoRA) b i (some q) l = some r)
    (META1 : m.blk = some b)
    (META2 : m.sz = i + init_data_list_size l) :
    ⊢@{iProp «Σ»} iprop(
      own (clightmemGS.clightmem_name «Σ»)
          (ULift.up (_has_size (some b)
            (i + init_data_list_size l))) -∗
      own (clightmemGS.clightmem_name «Σ»)
          ((ULift.up
            (((((Iris.Discrete.Auth.frag r : _pointstoRA),
                  (Iris.Discrete.CMRA.unit : _allocatedRA)),
                (Iris.Discrete.CMRA.unit : _blocksizeRA)),
              (Iris.Discrete.CMRA.unit : _blockaddressRA)) : memUR) : ClightMemRA)) -∗
      genv_points_to genv' m b q i l) := by
  obtain ⟨mvl, BYTE⟩ :=
    abstract_store_init_data_list_memval_exists genv'
      (Iris.Discrete.CMRA.unit : __pointstoRA) r b i q l RES
  have HEQ := store_init_data_list_some_q_eq genv'
    (Iris.Discrete.CMRA.unit : __pointstoRA) r b i q l mvl RES BYTE
  have HEQ' : r = __points_to b i mvl q := by
    simpa only [Iris.Discrete.CMRA.unit_right_id] using! HEQ
  have HFRAG : point_frag r = _points_to b i mvl q := by
    rw [HEQ']
    unfold point_frag _points_to
    rfl
  have HFRAGLIFT := congrArg ULift.up HFRAG
  unfold point_frag at HFRAGLIFT
  iintro #SZ POINT
  ieval (rewrite [HFRAGLIFT]) in POINT
  iapply (whole_points_to_to_genv genv' m b q i l mvl RAN0 (by
    rw [META2]
    exact RAN) META1 META2 BYTE)
  · ieval (rewrite [META2])
    iexact SZ
  · iexact POINT

private abbrev initTriple :=
  __pointstoRA × __allocatedRA × _blocksizeRA

private theorem initTriple_unit :
    (Iris.Discrete.CMRA.unit : initTriple) =
      ((Iris.Discrete.CMRA.unit : __pointstoRA),
        (Iris.Discrete.CMRA.unit : __allocatedRA),
        (Iris.Discrete.CMRA.unit : _blocksizeRA)) := rfl

private def allocated_frag (a : __allocatedRA) : memUR :=
  (((((Iris.Discrete.CMRA.unit : _pointstoRA),
      (Iris.Discrete.Auth.frag a : _allocatedRA)),
    (Iris.Discrete.CMRA.unit : _blocksizeRA))),
  (Iris.Discrete.CMRA.unit : _blockaddressRA))

private def size_frag (s : _blocksizeRA) : memUR :=
  (((((Iris.Discrete.CMRA.unit : _pointstoRA),
      (Iris.Discrete.CMRA.unit : _allocatedRA)),
    s)),
  (Iris.Discrete.CMRA.unit : _blockaddressRA))

private def user_frag (res : initTriple) : memUR :=
  ((((Iris.Discrete.Auth.frag res.1 : _pointstoRA),
      (Iris.Discrete.Auth.frag res.2.1 : _allocatedRA)),
    res.2.2),
  (Iris.Discrete.CMRA.unit : _blockaddressRA))

private theorem alloc_global_frame (sk : GEnv.t.{0})
    (res : initTriple) (b : block)
    (gd : globdef Clight.fundef Ctypes.type) :
    MemA.alloc_global sk res b gd =
      (MemA.alloc_global sk (Iris.Discrete.CMRA.unit : initTriple) b gd).map
        (fun d : initTriple => res • d) := by
  cases gd with
  | Gfun f =>
      simp only [MemA.alloc_global, Option.map_some]
      congr 1
      change
        (res.1, res.2.1 • __allocated_with b Unfreeable ((1 : Iris.Std.Qp) / 2),
          res.2.2 • __has_size (some b) 1) =
        (res.1 • (Iris.Discrete.CMRA.unit : __pointstoRA),
          res.2.1 • ((Iris.Discrete.CMRA.unit : __allocatedRA) •
            __allocated_with b Unfreeable ((1 : Iris.Std.Qp) / 2)),
          res.2.2 • ((Iris.Discrete.CMRA.unit : _blocksizeRA) •
            __has_size (some b) 1))
      simp
  | Gvar v =>
      simp only [MemA.alloc_global]
      split
      next r H =>
        simp only [Option.map_some]
        congr 1
      next H => rfl

private theorem alloc_globals_frame (sk l : GEnv.t.{0})
    (TC : type_cond l) (res : initTriple) (b : block) :
    MemA.alloc_globals sk res b l =
      (MemA.alloc_globals sk (Iris.Discrete.CMRA.unit : initTriple) b l).map
        (fun d : initTriple => res • d) := by
  induction l generalizing res b with
  | nil =>
      simp only [MemA.alloc_globals, Option.map_some]
      congr 1
      change res =
        (res.1 • (Iris.Discrete.CMRA.unit : __pointstoRA),
          res.2.1 • (Iris.Discrete.CMRA.unit : __allocatedRA),
          res.2.2 • (Iris.Discrete.CMRA.unit : _blocksizeRA))
      simp
  | cons hd l ih =>
      rcases hd with ⟨name, raw⟩
      have TCparts : Any.downcast
          (T := globdef Clight.fundef Ctypes.type) raw ≠ none ∧
          type_cond l := by
        simpa only [type_cond, List.forall_cons] using! TC
      simp only [MemA.alloc_globals]
      cases Hcast : Any.downcast
          (T := globdef Clight.fundef Ctypes.type) raw with
      | none => exact (TCparts.1 Hcast).elim
      | some gd =>
          simp only [Hcast]
          rw [alloc_global_frame]
          cases Hhead : MemA.alloc_global sk
              (Iris.Discrete.CMRA.unit : initTriple) b gd with
          | none => simp [Hhead]
          | some d =>
              simp only [Hhead, Option.map_some]
              have HL := ih TCparts.2 (res • d) b.succ
              have HD := ih TCparts.2 d b.succ
              rw [HL, HD]
              cases Hrest : MemA.alloc_globals sk
                  (Iris.Discrete.CMRA.unit : initTriple) b.succ l with
              | none => simp [Hrest]
              | some rest =>
                  simp only [Hrest, Option.map_some]
                  congr 1
                  exact Iris.Discrete.CMRA.assoc.symm

private theorem user_frag_op (x y : initTriple) :
    user_frag (x • y) = user_frag x • user_frag y := by
  unfold user_frag
  change
    (((Iris.Discrete.Auth.frag (x.1 • y.1),
        Iris.Discrete.Auth.frag (x.2.1 • y.2.1)),
      x.2.2 • y.2.2), (Iris.Discrete.CMRA.unit : _blockaddressRA)) =
    (((Iris.Discrete.Auth.frag (F := Iris.Discrete.PNat) x.1 • Iris.Discrete.Auth.frag (F := Iris.Discrete.PNat) y.1,
        Iris.Discrete.Auth.frag (F := Iris.Discrete.PNat) x.2.1 •
          Iris.Discrete.Auth.frag (F := Iris.Discrete.PNat) y.2.1),
      x.2.2 • y.2.2),
      (Iris.Discrete.CMRA.unit : _blockaddressRA) •
        (Iris.Discrete.CMRA.unit : _blockaddressRA))
  rw [Iris.Discrete.Auth.frag_op, Iris.Discrete.Auth.frag_op, Iris.Discrete.CMRA.unit_left_id]

private theorem user_frag_components (p : __pointstoRA)
    (a : __allocatedRA) (s : _blocksizeRA) :
    user_frag (p, a, s) =
      (point_frag p • allocated_frag a) • size_frag s := by
  let pa : memUR :=
    ((((Iris.Discrete.Auth.frag p : _pointstoRA),
        (Iris.Discrete.Auth.frag a : _allocatedRA)),
      (Iris.Discrete.CMRA.unit : _blocksizeRA)),
    (Iris.Discrete.CMRA.unit : _blockaddressRA))
  have Hpa : point_frag p • allocated_frag a = pa := by
    unfold point_frag allocated_frag pa
    have H := (memUR_op
      (Iris.Discrete.Auth.frag p) (Iris.Discrete.CMRA.unit : _pointstoRA)
      (Iris.Discrete.CMRA.unit : _allocatedRA) (Iris.Discrete.Auth.frag a)
      (Iris.Discrete.CMRA.unit : _blocksizeRA) (Iris.Discrete.CMRA.unit : _blocksizeRA)
      (Iris.Discrete.CMRA.unit : _blockaddressRA)
      (Iris.Discrete.CMRA.unit : _blockaddressRA)).symm
    simpa using! H
  have Hpas : pa • size_frag s = user_frag (p, a, s) := by
    unfold pa size_frag user_frag
    have H := (memUR_op
      (Iris.Discrete.Auth.frag p) (Iris.Discrete.CMRA.unit : _pointstoRA)
      (Iris.Discrete.Auth.frag a) (Iris.Discrete.CMRA.unit : _allocatedRA)
      (Iris.Discrete.CMRA.unit : _blocksizeRA) s
      (Iris.Discrete.CMRA.unit : _blockaddressRA)
      (Iris.Discrete.CMRA.unit : _blockaddressRA)).symm
    simpa using! H
  exact ((congrArg (fun x : memUR => x • size_frag s) Hpa).trans Hpas).symm

private theorem point_frag_unit :
    point_frag (Iris.Discrete.CMRA.unit : __pointstoRA) = (Iris.Discrete.CMRA.unit : memUR) := by
  unfold point_frag Iris.Discrete.Auth.frag Iris.Discrete.View.Frag
  rfl

private theorem user_frag_no_points (a : __allocatedRA)
    (s : _blocksizeRA) :
    user_frag ((Iris.Discrete.CMRA.unit : __pointstoRA), a, s) =
      allocated_frag a • size_frag s := by
  rw [user_frag_components, point_frag_unit, Iris.Discrete.CMRA.unit_left_id]

private def global_metadata (b : block) (sz : _root_.Int)
    (POS : 0 < sz) : metadata :=
  { blk := some b
    sz := sz
    SZPOS := by
      intro _
      exact POS }

private theorem global_is_alive (b : block) (sz : _root_.Int)
    (POS : 0 < sz) (MAX : sz ≤ Ptrofs.max_unsigned) :
    ⊢@{iProp «Σ»} iprop(
      own (clightmemGS.clightmem_name «Σ»)
        (ULift.up (_allocated_with b Unfreeable ((1 : Iris.Std.Qp) / 2)) :
          ClightMemRA) -∗
      own (clightmemGS.clightmem_name «Σ»)
        (ULift.up (_has_size (some b) sz) :
          ClightMemRA) -∗
      is_alive (global_metadata b sz POS) Unfreeable ((1 : Iris.Std.Qp) / 2)
        (Vptr b Ptrofs.zero)) := by
  iintro A S
  iunfold is_alive
  ieval (rewrite [Seal.sealing_eq])
  iunfold has_offset
  ieval (simp [global_metadata])
  isplitl [A]
  · iexact A
  · iunfold _has_offset
    ieval (rewrite [Seal.sealing_eq])
    isplitl [S]
    · iexact S
    · ipure_intro
      exact ⟨rfl, rfl, MAX⟩

private theorem global_var_permission (genv : GEnv.t.{0})
    (v : globvar Ctypes.type) (b : block) (r : __pointstoRA) (q : Iris.Std.Qp)
    (POS : 0 < init_data_list_size v.gvar_init)
    (MAX : init_data_list_size v.gvar_init ≤ Ptrofs.max_unsigned)
    (RES : MemA.store_init_data_list genv
      (Iris.Discrete.CMRA.unit : __pointstoRA) b 0 (some q) v.gvar_init = some r) :
    ⊢@{iProp «Σ»} iprop(
      own (clightmemGS.clightmem_name «Σ»)
        (ULift.up (user_frag
          (r, __allocated_with b Unfreeable ((1 : Iris.Std.Qp) / 2),
            __has_size (some b) (init_data_list_size v.gvar_init))) :
          ClightMemRA) -∗
      ∃ m,
        is_alive m Unfreeable ((1 : Iris.Std.Qp) / 2) (Vptr b Ptrofs.zero) ∗
        genv_points_to genv m b q 0 v.gvar_init) := by
  have HSPLIT := congrArg
    (fun x : memUR => (ULift.up x : ClightMemRA))
    (user_frag_components r
      (__allocated_with b Unfreeable ((1 : Iris.Std.Qp) / 2))
      (__has_size (some b) (init_data_list_size v.gvar_init)))
  have HAL :
      allocated_frag (__allocated_with b Unfreeable ((1 : Iris.Std.Qp) / 2)) =
        _allocated_with b Unfreeable ((1 : Iris.Std.Qp) / 2) := by
    unfold allocated_frag _allocated_with
    rfl
  have HSZ : size_frag
      (__has_size (some b) (init_data_list_size v.gvar_init)) =
        _has_size (some b) (init_data_list_size v.gvar_init) := by
    unfold size_frag _has_size
    rfl
  rw [HAL, HSZ] at HSPLIT
  change
    (ULift.up (user_frag
      (r, __allocated_with b Unfreeable ((1 : Iris.Std.Qp) / 2),
        __has_size (some b) (init_data_list_size v.gvar_init))) :
      ClightMemRA) =
    ((ULift.up (point_frag r) : ClightMemRA) •
      (ULift.up (_allocated_with b Unfreeable ((1 : Iris.Std.Qp) / 2)) :
        ClightMemRA)) •
      (ULift.up (_has_size
        (some b) (init_data_list_size v.gvar_init)) :
        ClightMemRA) at HSPLIT
  iintro H
  ieval (rewrite [HSPLIT, own_op, own_op]) in H
  icases H with ⟨⟨POINT, ALLOC⟩, #SIZE⟩
  iexists global_metadata b (init_data_list_size v.gvar_init) POS
  isplitl [ALLOC]
  · ihave LIVE := global_is_alive b
      (init_data_list_size v.gvar_init) POS MAX $$ ALLOC SIZE
    iexact LIVE
  · have HSAT := wf_satisfies_points_to («Σ» := «Σ») genv
      (global_metadata b (init_data_list_size v.gvar_init) POS)
      b q v.gvar_init r 0 (by omega) (by
        constructor
        · omega
        · simpa using! MAX) RES rfl (by
          simp [global_metadata])
    simp only [Int.zero_add] at HSAT
    iunfold point_frag in POINT
    ihave CONTENTS := HSAT $$ SIZE POINT
    iexact CONTENTS

private theorem alloc_globals_cons_success (sk : GEnv.t.{0})
    (name : String) (raw : Any.t.{0}) (l : GEnv.t.{0})
    (b : block) (res : initTriple)
    (TC : type_cond ((name, raw) :: l))
    (SUCC : MemA.alloc_globals sk (Iris.Discrete.CMRA.unit : initTriple) b
      ((name, raw) :: l) = some res) :
    ∃ gd d rest,
      Any.downcast (T := globdef Clight.fundef Ctypes.type) raw = some gd ∧
      MemA.alloc_global sk (Iris.Discrete.CMRA.unit : initTriple) b gd = some d ∧
      MemA.alloc_globals sk (Iris.Discrete.CMRA.unit : initTriple) b.succ l = some rest ∧
      res = d • rest := by
  have TCparts : Any.downcast
      (T := globdef Clight.fundef Ctypes.type) raw ≠ none ∧
      type_cond l := by
    simpa only [type_cond, List.forall_cons] using! TC
  simp only [MemA.alloc_globals] at SUCC
  cases Hcast : Any.downcast
      (T := globdef Clight.fundef Ctypes.type) raw with
  | none => exact (TCparts.1 Hcast).elim
  | some gd =>
      simp only [Hcast] at SUCC
      cases Hhead : MemA.alloc_global sk
          (Iris.Discrete.CMRA.unit : initTriple) b gd with
      | none => simp [Hhead] at SUCC
      | some d =>
          simp only [Hhead] at SUCC
          have Hframe := alloc_globals_frame sk l TCparts.2 d b.succ
          rw [Hframe] at SUCC
          cases Hrest : MemA.alloc_globals sk
              (Iris.Discrete.CMRA.unit : initTriple) b.succ l with
          | none => simp [Hrest] at SUCC
          | some rest =>
              simp only [Hrest, Option.map_some,
                Option.some.injEq] at SUCC
              exact ⟨gd, d, rest, rfl, Hhead, rfl, SUCC.symm⟩

private theorem mem_init_cond_tail (genv : GEnv.t.{0})
    (hd : String × Any.t.{0}) (l : GEnv.t.{0})
    (WF : mem_init_cond (hd :: l) genv) : mem_init_cond l genv := by
  constructor
  · have H := WF.1
    simp only [type_cond, List.forall_cons] at H
    exact H.2
  · intro s v Hin
    exact WF.2 s v (List.mem_cons_of_mem hd Hin)

private theorem wf_satisfies_aux (genv l : GEnv.t.{0})
    (b : block) (res : initTriple) (WF : mem_init_cond l genv)
    (SUCC : MemA.alloc_globals genv (Iris.Discrete.CMRA.unit : initTriple) b l =
      some res) :
    ⊢@{iProp «Σ»} iprop(
      own (clightmemGS.clightmem_name «Σ»)
        (ULift.up (user_frag res) : ClightMemRA) -∗
      genv_permissions_uncaptured genv l b) := by
  induction l generalizing b res with
  | nil =>
      simp only [MemA.alloc_globals, Option.some.injEq] at SUCC
      subst res
      iintro _
      iemp_intro
  | cons hd l ih =>
      rcases hd with ⟨name, raw⟩
      obtain ⟨gd, d, rest, Hcast, Hhead, Hrest, Hres⟩ :=
        alloc_globals_cons_success genv name raw l b res WF.1 SUCC
      have WFt := mem_init_cond_tail genv (name, raw) l WF
      have HUSER :
          (ULift.up (user_frag res) : ClightMemRA) =
            (ULift.up (user_frag d) : ClightMemRA) •
              (ULift.up (user_frag rest) : ClightMemRA) := by
        rw [Hres, user_frag_op]
        rfl
      iintro ALL
      ieval (rewrite [HUSER, own_op]) in ALL
      icases ALL with ⟨HEAD, TAIL⟩
      ihave REST := ih b.succ rest WFt Hrest $$ TAIL
      cases gd with
      | Gfun f =>
          simp only [initTriple_unit, MemA.alloc_global, Option.some.injEq,
            Iris.Discrete.CMRA.unit_left_id] at Hhead
          subst d
          have HNO := congrArg
            (fun x : memUR => (ULift.up x : ClightMemRA))
            (user_frag_no_points
              (__allocated_with b Unfreeable ((1 : Iris.Std.Qp) / 2))
              (__has_size (some b) 1))
          have HAL : allocated_frag
              (__allocated_with b Unfreeable ((1 : Iris.Std.Qp) / 2)) =
                _allocated_with b Unfreeable ((1 : Iris.Std.Qp) / 2) := by
            unfold allocated_frag _allocated_with
            rfl
          have HSZ : size_frag (__has_size (some b) 1) =
              _has_size (some b) 1 := by
            unfold size_frag _has_size
            rfl
          rw [HAL, HSZ] at HNO
          change
            (ULift.up (user_frag
              ((Iris.Discrete.CMRA.unit : __pointstoRA),
                __allocated_with b Unfreeable ((1 : Iris.Std.Qp) / 2),
                __has_size (some b) 1)) : ClightMemRA) =
              (ULift.up (_allocated_with b Unfreeable ((1 : Iris.Std.Qp) / 2)) :
                ClightMemRA) •
              (ULift.up (_has_size (some b) 1) : ClightMemRA) at HNO
          ieval (rewrite [HNO, own_op]) in HEAD
          icases HEAD with ⟨ALLOC, #SIZE⟩
          have HMAX1 : (1 : _root_.Int) ≤ Ptrofs.max_unsigned := by
            simp [Ptrofs.max_unsigned, wordMaxUnsigned, Ptrofs.wordsize,
              Archi.ptr64, wordModulus]
          simp only [genv_permissions_uncaptured, Hcast]
          iexists global_metadata b 1 (by omega)
          isplitl [ALLOC]
          · ihave LIVE := global_is_alive b 1 (by omega) HMAX1 $$
                ALLOC SIZE
            iexact LIVE
          · iexact REST
      | Gvar v =>
          have Hup :
              ((Gvar v)↑) = raw :=
            Any.downcast_upcast (Gvar v) raw Hcast
          have Hmem :
              (name,
                (Gvar v)↑) ∈
                (name, raw) :: l :=
            List.mem_cons.mpr (Or.inl (Prod.ext rfl Hup))
          have HW := WF.2 name v Hmem
          have POS := HW.2.1.1
          have MAX := HW.2.1.2
          cases HP : Genv.perm_globvar v with
          | Freeable =>
              simp only [initTriple_unit, MemA.alloc_global, HP] at Hhead
              cases Hstore : MemA.store_init_data_list genv
                  (Iris.Discrete.CMRA.unit : __pointstoRA) b 0 (some 1) v.gvar_init with
              | none => simp [Hstore] at Hhead
              | some r =>
                  simp only [Hstore, Option.some.injEq, initTriple_unit,
                    Iris.Discrete.CMRA.unit_left_id] at Hhead
                  subst d
                  simp only [genv_permissions_uncaptured, Hcast, HP]
                  isplitl [HEAD]
                  · ihave CUR := global_var_permission genv v b r 1
                        POS MAX Hstore $$ HEAD
                    iexact CUR
                  · iexact REST
          | Writable =>
              simp only [initTriple_unit, MemA.alloc_global, HP] at Hhead
              cases Hstore : MemA.store_init_data_list genv
                  (Iris.Discrete.CMRA.unit : __pointstoRA) b 0 (some 1) v.gvar_init with
              | none => simp [Hstore] at Hhead
              | some r =>
                  simp only [Hstore, Option.some.injEq, initTriple_unit,
                    Iris.Discrete.CMRA.unit_left_id] at Hhead
                  subst d
                  simp only [genv_permissions_uncaptured, Hcast, HP]
                  isplitl [HEAD]
                  · ihave CUR := global_var_permission genv v b r 1
                        POS MAX Hstore $$ HEAD
                    iexact CUR
                  · iexact REST
          | Readable =>
              simp only [initTriple_unit, MemA.alloc_global, HP] at Hhead
              cases Hstore : MemA.store_init_data_list genv
                  (Iris.Discrete.CMRA.unit : __pointstoRA) b 0
                  (some ((1 : Iris.Std.Qp) / 2)) v.gvar_init with
              | none => simp [Hstore] at Hhead
              | some r =>
                  simp only [Hstore, Option.some.injEq, initTriple_unit,
                    Iris.Discrete.CMRA.unit_left_id] at Hhead
                  subst d
                  simp only [genv_permissions_uncaptured, Hcast, HP]
                  isplitl [HEAD]
                  · ihave CUR := global_var_permission genv v b r
                        ((1 : Iris.Std.Qp) / 2) POS MAX Hstore $$ HEAD
                    iexact CUR
                  · iexact REST
          | Nonempty =>
              simp only [initTriple_unit, MemA.alloc_global, HP] at Hhead
              cases Hstore : MemA.store_init_data_list genv
                  (Iris.Discrete.CMRA.unit : __pointstoRA) b 0 none v.gvar_init with
              | none => simp [Hstore] at Hhead
              | some r =>
                  simp only [Hstore, Option.some.injEq, initTriple_unit,
                    Iris.Discrete.CMRA.unit_left_id] at Hhead
                  subst d
                  have Hr := store_init_data_list_nonempty genv b 0
                    v.gvar_init (Iris.Discrete.CMRA.unit : __pointstoRA) r Hstore
                  subst r
                  have HNO := congrArg
                    (fun x : memUR => (ULift.up x : ClightMemRA))
                    (user_frag_no_points
                      (__allocated_with b Unfreeable ((1 : Iris.Std.Qp) / 2))
                      (__has_size (some b)
                        (init_data_list_size v.gvar_init)))
                  have HAL : allocated_frag
                      (__allocated_with b Unfreeable ((1 : Iris.Std.Qp) / 2)) =
                        _allocated_with b Unfreeable ((1 : Iris.Std.Qp) / 2) := by
                    unfold allocated_frag _allocated_with
                    rfl
                  have HSZ : size_frag (__has_size (some b)
                      (init_data_list_size v.gvar_init)) =
                        _has_size (some b)
                          (init_data_list_size v.gvar_init) := by
                    unfold size_frag _has_size
                    rfl
                  rw [HAL, HSZ] at HNO
                  change
                    (ULift.up (user_frag
                      ((Iris.Discrete.CMRA.unit : __pointstoRA),
                        __allocated_with b Unfreeable ((1 : Iris.Std.Qp) / 2),
                        __has_size (some b)
                          (init_data_list_size v.gvar_init))) :
                      ClightMemRA) =
                    (ULift.up
                      (_allocated_with b Unfreeable ((1 : Iris.Std.Qp) / 2)) :
                      ClightMemRA) •
                    (ULift.up (_has_size (some b)
                      (init_data_list_size v.gvar_init)) :
                      ClightMemRA) at HNO
                  ieval (rewrite [HNO, own_op]) in HEAD
                  icases HEAD with ⟨ALLOC, #SIZE⟩
                  simp only [genv_permissions_uncaptured, Hcast, HP]
                  isplitl [ALLOC]
                  · iexists global_metadata b
                      (init_data_list_size v.gvar_init) POS
                    isplitl [ALLOC]
                    · ihave LIVE := global_is_alive b
                          (init_data_list_size v.gvar_init) POS MAX $$
                          ALLOC SIZE
                      iexact LIVE
                    · iemp_intro
                  · iexact REST

@[rocq_alias wf_satisfies]
theorem wf_satisfies (genv : GEnv.t.{0})
    (WF : mem_init_cond genv genv) :
    (own (clightmemGS.clightmem_name «Σ»)
      (ULift.up (MemA.user_init genv) : ClightMemRA) : iProp «Σ») ⊢
      genv_permissions_uncaptured genv genv Pos.P1 := by
  unfold MemA.user_init
  cases Halloc : MemA.alloc_globals genv
      ((Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit) : initTriple) Pos.P1 genv with
  | none =>
      have Hfail : MemI.load_mem genv = none :=
        (init_fail_iff genv).mp Halloc
      obtain ⟨m, Hload⟩ := load_mem_exists genv (by
        intro id v Hin
        have HW := WF.2 id v Hin
        exact ⟨HW.1, HW.2.2⟩)
      rw [Hload] at Hfail
      contradiction
  | some res =>
      change
        (own (clightmemGS.clightmem_name «Σ»)
          (ULift.up (user_frag res) : ClightMemRA) : iProp «Σ») ⊢
          genv_permissions_uncaptured genv genv Pos.P1
      iintro H
      ihave RES := wf_satisfies_aux
        genv genv Pos.P1 res WF Halloc $$ H
      iexact RES

@[rocq_alias has_size_dup]
theorem has_size_dup (ob : Option block) (z : _root_.Int) :
    __has_size ob z • __has_size ob z ≡ __has_size ob z := by
  change (__has_size ob z • __has_size ob z) = __has_size ob z
  have Hshot : (Shot z) • (Shot z) = Shot z := by
    unfold Shot
    change Csum.op (Csum.inr (Agree.toAgree z))
      (Csum.inr (Agree.toAgree z)) = Csum.inr (Agree.toAgree z)
    rw [← Csum.inr_op, Agree.agree_idemp]
  funext x
  rw [discreteFunLookupOp]
  unfold __has_size
  cases ob with
  | none =>
      cases x with
      | none =>
          change some (Shot z) • some (Shot z) = some (Shot z)
          rw [← OptionCMRA.some_op, Hshot]
      | some b => rfl
  | some b =>
      cases x with
      | none => rfl
      | some b' =>
          by_cases H : b' = b
          · simp only [H, ↓reduceIte]
            change some (Shot z) • some (Shot z) = some (Shot z)
            rw [← OptionCMRA.some_op, Hshot]
          · simp only [H, ↓reduceIte]
            rfl

private theorem op_idem (x y : _blocksizeRA)
    (HX : x • x = x) (HY : y • y = y) :
    (x • y) • (x • y) = x • y := by
  have Hmid : y • (x • y) = x • (y • y) := by
    calc
      y • (x • y) = (y • x) • y := Iris.Discrete.CMRA.assoc
      _ = (x • y) • y := congrArg (fun z : _blocksizeRA => z • y)
        (Iris.Discrete.CMRA.comm : y • x = x • y)
      _ = x • (y • y) := Iris.Discrete.CMRA.assoc.symm
  calc
    (x • y) • (x • y) = x • (y • (x • y)) := Iris.Discrete.CMRA.assoc.symm
    _ = x • (x • (y • y)) := congrArg (fun z : _blocksizeRA => x • z) Hmid
    _ = (x • x) • (y • y) := Iris.Discrete.CMRA.assoc
    _ = x • y := by rw [HX, HY]

private theorem size_dup_aux (sk' sk : GEnv.t.{0})
    (res out : initTriple) (b : block) (WF : type_cond sk)
    (IDEM : res.2.2 • res.2.2 = res.2.2)
    (SUCC : MemA.alloc_globals sk' res b sk = some out) :
    out.2.2 • out.2.2 = out.2.2 := by
  induction sk generalizing res out b with
  | nil =>
      simp only [MemA.alloc_globals, Option.some.injEq] at SUCC
      subst out
      exact IDEM
  | cons hd sk ih =>
      rcases hd with ⟨name, raw⟩
      have WFparts : Any.downcast
          (T := globdef Clight.fundef Ctypes.type) raw ≠ none ∧
          type_cond sk := by
        simpa only [type_cond, List.forall_cons] using! WF
      simp only [MemA.alloc_globals] at SUCC
      cases Hcast : Any.downcast
          (T := globdef Clight.fundef Ctypes.type) raw with
      | none => exact (WFparts.1 Hcast).elim
      | some gd =>
          simp only [Hcast] at SUCC
          cases Halloc : MemA.alloc_global sk' res b gd with
          | none => simp [Halloc] at SUCC
          | some res' =>
              simp only [Halloc] at SUCC
              obtain ⟨z, HEQ⟩ :=
                alloc_global_size_eq sk' res res' b gd Halloc
              have HIDEM : res'.2.2 • res'.2.2 = res'.2.2 := by
                rw [HEQ]
                apply op_idem res.2.2 (__has_size (some b) z) IDEM
                exact has_size_dup (some b) z
              exact ih res' out b.succ WFparts.2 HIDEM SUCC

@[rocq_alias size_dup]
theorem size_dup (sk' sk : GEnv.t.{0}) (p : __pointstoRA)
    (a : __allocatedRA) (s : _blocksizeRA) (WF : type_cond sk)
    (SUCC : MemA.alloc_globals sk'
      ((Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit) :
        __pointstoRA × __allocatedRA × _blocksizeRA)
      Pos.P1 sk = some (p, a, s)) :
    s • s ≡ s := by
  change s • s = s
  exact size_dup_aux sk' sk
    ((Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit) : initTriple)
    (p, a, s) Pos.P1 WF Iris.Discrete.CMRA.unit_left_id SUCC

private def init_size_tail (genv : GEnv.t.{0}) : _blocksizeRA := fun ob =>
  match ob with
  | some b =>
      if b.toNat < (Pos.of_succ_nat genv.length).toNat then none
      else some Pending
  | none => some (Shot (0 : _root_.Int))

private def init_size_all : _blocksizeRA := fun ob =>
  match ob with
  | some _ => some Pending
  | none => some (Shot (0 : _root_.Int))

private def init_address : _blockaddressRA := fun ob =>
  match ob with
  | some _ => some Pending
  | none => some (Shot Ptrofs.zero)

private theorem shot_idem {A : Type _} (x : A) :
    (Shot x) • (Shot x) = Shot x := by
  unfold Shot
  change Csum.op (Csum.inr (Agree.toAgree x))
    (Csum.inr (Agree.toAgree x)) = Csum.inr (Agree.toAgree x)
  rw [← Csum.inr_op, Agree.agree_idemp]

private theorem init_size_tail_none (genv : GEnv.t.{0}) :
    init_size_tail genv • __has_size none 0 = init_size_tail genv := by
  funext ob
  rw [discreteFunLookupOp]
  cases ob with
  | none =>
      change (some (Shot (0 : _root_.Int)) :
        Option (oneshotR _root_.Int)) • some (Shot (0 : _root_.Int)) =
          some (Shot (0 : _root_.Int))
      rw [← OptionCMRA.some_op, shot_idem]
  | some b =>
      change init_size_tail genv (some b) •
        (Iris.Discrete.CMRA.unit : Option (oneshotR _root_.Int)) =
          init_size_tail genv (some b)
      rw [Iris.Discrete.CMRA.unit_right_id]

private theorem init_size_all_none :
    init_size_all • __has_size none 0 = init_size_all := by
  funext ob
  rw [discreteFunLookupOp]
  cases ob with
  | none =>
      change (some (Shot (0 : _root_.Int)) :
        Option (oneshotR _root_.Int)) • some (Shot (0 : _root_.Int)) =
          some (Shot (0 : _root_.Int))
      rw [← OptionCMRA.some_op, shot_idem]
  | some b =>
      change some (Pending : oneshotR _root_.Int) •
        (Iris.Discrete.CMRA.unit : Option (oneshotR _root_.Int)) = some Pending
      rw [Iris.Discrete.CMRA.unit_right_id]

private theorem init_address_base :
    init_address • __has_base none Ptrofs.zero = init_address := by
  funext ob
  rw [discreteFunLookupOp]
  cases ob with
  | none =>
      change (some (Shot Ptrofs.zero) : Option (oneshotR ptrofsO)) •
        some (Shot Ptrofs.zero) = some (Shot Ptrofs.zero)
      rw [← OptionCMRA.some_op, shot_idem]
  | some b =>
      change some (Pending : oneshotR ptrofsO) •
        (Iris.Discrete.CMRA.unit : Option (oneshotR ptrofsO)) = some Pending
      rw [Iris.Discrete.CMRA.unit_right_id]

private theorem init_size_all_valid : ✓ init_size_all := by
  intro ob
  cases ob with
  | none => exact Iris.Agree.toAgree_valid
  | some b => trivial

private theorem init_address_valid : ✓ init_address := by
  intro ob
  cases ob with
  | none => exact Iris.Agree.toAgree_valid
  | some b => trivial

private theorem allocationsSeparated_pending
    (p : _pointstoRA) (a : _allocatedRA) (s : _blocksizeRA)
    (c : _blockaddressRA)
    (HC : ∀ b, c (some b) = some (Pending : oneshotR ptrofsO)) :
    allocationsSeparated ((((p, a), s), c) : memUR) := by
  intro b0 b1 tg0 tg1 sz0 sz1 a0 a1 Hsz0 Hsz1 Hne
    HA0 HS0 HC0 HA1 HS1 HC1
  change c (some b0) = some (Shot a0) at HC0
  rw [HC b0] at HC0
  simp [Pending, Shot] at HC0

private theorem pointsSeparated_pending
    (p : _pointstoRA) (a : _allocatedRA) (s : _blocksizeRA)
    (c : _blockaddressRA)
    (HC : ∀ b, c (some b) = some (Pending : oneshotR ptrofsO)) :
    pointsSeparated ((((p, a), s), c) : memUR) := by
  intro b0 b1 mv0 mv1 z0 z1 sz0 sz1 a0 a1 Hz0 Hz1 Hne
    HP0 HS0 HC0 HP1 HS1 HC1
  change c (some b0) = some (Shot a0) at HC0
  rw [HC b0] at HC0
  simp [Pending, Shot] at HC0

private theorem mem_valid_pending
    (p : _pointstoRA) (a : _allocatedRA) (s : _blocksizeRA)
    (c : _blockaddressRA) (HP : ✓ p) (HA : ✓ a) (HS : ✓ s)
    (HC : ✓ c)
    (HPEND : ∀ b, c (some b) = some (Pending : oneshotR ptrofsO)) :
    Iris.Discrete.CMRA.Valid (α := memUR) ((((p, a), s), c) : memUR) := by
  change memValid ((((p, a), s), c) : memUR)
  unfold memValid
  refine ⟨?_, allocationsSeparated_pending p a s c HPEND,
    pointsSeparated_pending p a s c HPEND⟩
  exact ⟨⟨⟨HP, HA⟩, HS⟩, HC⟩

private theorem combine_res_parts
    (pr : _pointstoRA) (ar : _allocatedRA)
    (sr : _blocksizeRA) (cr : _blockaddressRA) :
    Iris.Discrete.CMRA.op (α := memUR)
      (Iris.Discrete.CMRA.op (α := memUR)
        ((((pr, ar), sr), cr) : memUR) (_has_size none 0))
      (_has_base none Ptrofs.zero) =
    ((((pr, ar), sr • __has_size none 0),
      cr • __has_base none Ptrofs.zero) : memUR) := by
  have H1 :
      Iris.Discrete.CMRA.op (α := memUR)
          ((((pr, ar), sr), cr) : memUR) (_has_size none 0) =
        ((((pr, ar), sr • __has_size none 0), cr) : memUR) := by
    unfold _has_size
    simpa only [Iris.Discrete.CMRA.unit_right_id] using!
      (memUR_op pr (Iris.Discrete.CMRA.unit : _pointstoRA)
        ar (Iris.Discrete.CMRA.unit : _allocatedRA)
        sr (__has_size none 0)
        cr (Iris.Discrete.CMRA.unit : _blockaddressRA)).symm
  rw [H1]
  unfold _has_base
  simpa only [Iris.Discrete.CMRA.unit_right_id] using!
    (memUR_op pr (Iris.Discrete.CMRA.unit : _pointstoRA)
      ar (Iris.Discrete.CMRA.unit : _allocatedRA)
      (sr • __has_size none 0) (Iris.Discrete.CMRA.unit : _blocksizeRA)
      cr (__has_base none Ptrofs.zero)).symm

private theorem combine_init_parts
    (pu pr : _pointstoRA) (au ar : _allocatedRA)
    (su sr : _blocksizeRA) (cu cr : _blockaddressRA) :
    Iris.Discrete.CMRA.op (α := memUR) ((((pu, au), su), cu) : memUR)
      (Iris.Discrete.CMRA.op (α := memUR)
        (Iris.Discrete.CMRA.op (α := memUR)
          ((((pr, ar), sr), cr) : memUR) (_has_size none 0))
        (_has_base none Ptrofs.zero)) =
    ((((pu • pr, au • ar), su • (sr • __has_size none 0)),
      cu • (cr • __has_base none Ptrofs.zero)) : memUR) := by
  have H1 :
      Iris.Discrete.CMRA.op (α := memUR)
          ((((pr, ar), sr), cr) : memUR) (_has_size none 0) =
        ((((pr, ar), sr • __has_size none 0), cr) : memUR) := by
    unfold _has_size
    simpa only [Iris.Discrete.CMRA.unit_right_id] using!
      (memUR_op pr (Iris.Discrete.CMRA.unit : _pointstoRA)
        ar (Iris.Discrete.CMRA.unit : _allocatedRA)
        sr (__has_size none 0)
        cr (Iris.Discrete.CMRA.unit : _blockaddressRA)).symm
  rw [H1]
  have H2 :
      Iris.Discrete.CMRA.op (α := memUR)
          ((((pr, ar), sr • __has_size none 0), cr) : memUR)
          (_has_base none Ptrofs.zero) =
        ((((pr, ar), sr • __has_size none 0),
          cr • __has_base none Ptrofs.zero) : memUR) := by
    unfold _has_base
    simpa only [Iris.Discrete.CMRA.unit_right_id] using!
      (memUR_op pr (Iris.Discrete.CMRA.unit : _pointstoRA)
        ar (Iris.Discrete.CMRA.unit : _allocatedRA)
        (sr • __has_size none 0) (Iris.Discrete.CMRA.unit : _blocksizeRA)
        cr (__has_base none Ptrofs.zero)).symm
  rw [H2]
  exact (memUR_op pu pr au ar su (sr • __has_size none 0)
    cu (cr • __has_base none Ptrofs.zero)).symm

private theorem init_success_valid (genv : GEnv.t.{0})
    (p : __pointstoRA) (a : __allocatedRA) (s : _blocksizeRA)
    (WF : type_cond genv)
    (SUCC : MemA.alloc_globals genv
      ((Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit) :
        __pointstoRA × __allocatedRA × _blocksizeRA)
      Pos.P1 genv = some (p, a, s)) :
    Iris.Discrete.CMRA.Valid (α := memUR)
      (((((Iris.Discrete.Auth.frag p : _pointstoRA) •
            Iris.Discrete.Auth.auth (Iris.Discrete.DFrac.own (1 : Iris.Discrete.PNat)) p,
          (Iris.Discrete.Auth.frag a : _allocatedRA) •
            Iris.Discrete.Auth.auth (Iris.Discrete.DFrac.own (1 : Iris.Discrete.PNat)) a),
        s • ((s • init_size_tail genv) • __has_size none 0)),
      init_address • __has_base none Ptrofs.zero) : memUR) := by
  apply mem_valid_pending
  · rw [Iris.Discrete.CMRA.comm]
    exact Iris.Discrete.Auth.both_valid_2 (valid_point genv genv p a s SUCC)
      (Iris.Discrete.CMRA.inc_refl p)
  · rw [Iris.Discrete.CMRA.comm]
    exact Iris.Discrete.Auth.both_valid_2 (valid_alloc genv genv p a s SUCC)
      (Iris.Discrete.CMRA.inc_refl a)
  · have HD : s • s = s := size_dup genv genv p a s WF SUCC
    have HEQ :
        s • ((s • init_size_tail genv) • __has_size none 0) =
          s • init_size_tail genv := by
      calc
        s • ((s • init_size_tail genv) • __has_size none 0) =
            (s • s) • (init_size_tail genv • __has_size none 0) := by
              rw [← Iris.Discrete.CMRA.assoc, Iris.Discrete.CMRA.assoc]
        _ = s • init_size_tail genv := by
          rw [HD, init_size_tail_none]
    rw [HEQ]
    simpa [init_size_tail, Plt] using! valid_size genv genv p a s SUCC
  · rw [init_address_base]
    exact init_address_valid
  · intro b
    rw [init_address_base]
    rfl

private theorem init_failure_valid :
    Iris.Discrete.CMRA.Valid (α := memUR)
      (((((Iris.Discrete.Auth.auth (Iris.Discrete.DFrac.own (1 : Iris.Discrete.PNat))
              (Iris.Discrete.CMRA.unit : __pointstoRA) : _pointstoRA),
          (Iris.Discrete.Auth.auth (Iris.Discrete.DFrac.own (1 : Iris.Discrete.PNat))
              (Iris.Discrete.CMRA.unit : __allocatedRA) : _allocatedRA)),
        init_size_all • __has_size none 0),
      init_address • __has_base none Ptrofs.zero) : memUR) := by
  apply mem_valid_pending
  · exact Iris.Discrete.Auth.auth_valid.mpr Iris.Discrete.CMRA.unit_valid
  · exact Iris.Discrete.Auth.auth_valid.mpr Iris.Discrete.CMRA.unit_valid
  · rw [init_size_all_none]
    exact init_size_all_valid
  · rw [init_address_base]
    exact init_address_valid
  · intro b
    rw [init_address_base]
    rfl

@[rocq_alias init_res_wf]
theorem init_res_wf (genv : GEnv.t.{0}) (WF : type_cond genv) :
    Iris.Discrete.CMRA.Valid (α := memUR)
      (Iris.Discrete.CMRA.op (MemA.user_init genv)
        (Iris.Discrete.CMRA.op
          (Iris.Discrete.CMRA.op (MemA.res_init genv) (_has_size none 0))
          (_has_base none Ptrofs.zero))) := by
  unfold MemA.user_init MemA.res_init
  cases Halloc : MemA.alloc_globals genv
      ((Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit, Iris.Discrete.CMRA.unit) :
        __pointstoRA × __allocatedRA × _blocksizeRA)
      Pos.P1 genv with
  | none =>
      simp only
      change Iris.Discrete.CMRA.Valid (α := memUR)
        (Iris.Discrete.CMRA.op
          (Iris.Discrete.CMRA.op
            ((((Iris.Discrete.Auth.auth (Iris.Discrete.DFrac.own (1 : Iris.Discrete.PNat))
                    (Iris.Discrete.CMRA.unit : __pointstoRA),
                Iris.Discrete.Auth.auth (Iris.Discrete.DFrac.own (1 : Iris.Discrete.PNat))
                    (Iris.Discrete.CMRA.unit : __allocatedRA)),
              init_size_all), init_address) : memUR)
            (_has_size none 0))
          (_has_base none Ptrofs.zero))
      rw [combine_res_parts]
      exact init_failure_valid
  | some res =>
      rcases res with ⟨p, a, s⟩
      simp only
      change Iris.Discrete.CMRA.Valid (α := memUR)
        (Iris.Discrete.CMRA.op
          ((((Iris.Discrete.Auth.frag p : _pointstoRA),
              (Iris.Discrete.Auth.frag a : _allocatedRA)), s),
            (Iris.Discrete.CMRA.unit : _blockaddressRA))
          (Iris.Discrete.CMRA.op
            (Iris.Discrete.CMRA.op
              ((((Iris.Discrete.Auth.auth (Iris.Discrete.DFrac.own (1 : Iris.Discrete.PNat)) p,
                  Iris.Discrete.Auth.auth (Iris.Discrete.DFrac.own (1 : Iris.Discrete.PNat)) a),
                s • init_size_tail genv), init_address) : memUR)
              (_has_size none 0))
            (_has_base none Ptrofs.zero)))
      rw [combine_init_parts]
      simp only [Iris.Discrete.CMRA.unit_left_id]
      exact init_success_valid genv p a s WF Halloc

private theorem uninit_r_one_valid : ✓ (uninit_r (1 : Iris.Std.Qp)) := by
  unfold uninit_r
  change ✓ (Csum.inl ((1 : Iris.Std.Qp), Agree.toAgree ()) :
    Csum (Iris.Std.Qp × Iris.Discrete.Agree Unit) (Iris.Discrete.Agree Unit))
  rw [Csum.inl_valid]
  exact ⟨Iris.Qp.valid_one, Iris.Agree.toAgree_valid⟩

private theorem uninit_r_half_op :
    uninit_r (1 : Iris.Std.Qp) =
      uninit_r ((1 : Iris.Std.Qp) / 2) •
        uninit_r ((1 : Iris.Std.Qp) / 2) := by
  unfold uninit_r
  apply ULift.ext
  change Csum.inl ((1 : Iris.Std.Qp), Agree.toAgree ()) =
    Csum.op
      (Csum.inl (((1 : Iris.Std.Qp) / 2), Agree.toAgree ()))
      (Csum.inl (((1 : Iris.Std.Qp) / 2), Agree.toAgree ()))
  rw [← Csum.inl_op]
  congr 1
  apply Prod.ext
  · exact Iris.Std.Qp.half_half.symm
  · exact (Agree.agree_idemp (Agree.toAgree ())).symm

omit [clightmemGS «Σ»] in
@[rocq_alias clight_mem_alloc]
theorem clight_mem_alloc [hpre : clightmemGpreS «Σ»]
    (genv : GEnv.t.{0}) (T : type_cond genv)
    (M : mem_init_cond genv genv) :
    ⊢@{iProp «Σ»} o=> ∃ (_ : clightmemGS «Σ»),
      iprop(uninit ((1 : Iris.Std.Qp) / 2) ∗ MemA.InitCond genv) := by
  let instMem : inG ClightMemRA «Σ» := hpre.clightmem_memRA_inG
  imod (own_alloc
    (a :=
      (ULift.up (MemA.user_init genv) : ClightMemRA) •
        (((ULift.up (MemA.res_init genv) : ClightMemRA) •
            (ULift.up (_has_size none 0) : ClightMemRA)) •
          (ULift.up (_has_base none Ptrofs.zero) : ClightMemRA)))
    (by
      change Iris.Discrete.CMRA.Valid (α := memUR)
        (Iris.Discrete.CMRA.op (MemA.user_init genv)
          (Iris.Discrete.CMRA.op
            (Iris.Discrete.CMRA.op (MemA.res_init genv) (_has_size none 0))
            (_has_base none Ptrofs.zero)))
      exact init_res_wf genv T)) as (γ) H
  ieval (rewrite [own_op]) in H
  icases H with ⟨A, H⟩
  ieval (rewrite [own_op]) in H
  icases H with ⟨H, D⟩
  ieval (rewrite [own_op]) in H
  icases H with ⟨B, C⟩
  let instInit : inG initR «Σ» := hpre.clightmem_initRA_inG
  imod (own_alloc
    (a := uninit_r (1 : Iris.Std.Qp)) uninit_r_one_valid) as (γ0) E
  ieval (rewrite [uninit_r_half_op, own_op]) in E
  icases E with ⟨E, F⟩
  let Hmem : clightmemGS «Σ» :=
    { toclightmemGpreS := hpre
      clightmem_name := γ
      clightinit_name := γ0 }
  let _ : clightmemGS «Σ» := Hmem
  ihave PERM := wf_satisfies genv M $$ A
  iapply own_bupd_intro
  iexists Hmem
  iunfold MemA.InitCond, uninit
  iframe

end

end ClightPlus
