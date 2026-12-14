/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Examples.XorList.XorA
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Facts about the xor-list representation

Lean port of `examples/xorlist/XorFacts.v`.
-/

namespace ClightPlus.XorList

open CRIS itreeS
open Iris BI Iris.Std Iris.ProofMode
open Ctypes

set_option linter.style.nameCheck false
set_option linter.unusedVariables false
set_option maxHeartbeats 10000000

noncomputable section

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α]
variable [_crisG : crisG Γ «Σ» α β τ]
variable [_clightmemG : clightmemGS «Σ»]

@[rocq_alias vlong_inject]
theorem vlong_inject (x y : Int64.int) : Vlong x = Vlong y → x = y := by
  intro H
  injection H

/- `lxor_size` and `int64_ptrofs_xor_comm` also occur in
`mem/ClightPlusMemA.v`; qualify only their porting aliases to avoid alias
collisions while retaining the exact Lean declaration names in this module. -/
@[rocq_alias XorFacts.lxor_size]
theorem lxor_size (a b : _root_.Int)
    (HA : 0 ≤ a ∧ a ≤ Ptrofs.max_unsigned)
    (HB : 0 ≤ b ∧ b ≤ Ptrofs.max_unsigned) :
    0 ≤ _root_.Int.xor a b ∧
      _root_.Int.xor a b ≤ Ptrofs.max_unsigned :=
  ClightPlus.lxor_size a b HA HB

@[rocq_alias XorFacts.int64_ptrofs_xor_comm]
theorem int64_ptrofs_xor_comm (p1 p2 : ptrofs) :
    Int64.xor (Ptrofs.to_int64 p1) (Ptrofs.to_int64 p2) =
      Ptrofs.to_int64 (Ptrofs.xor p1 p2) :=
  ClightPlus.int64_ptrofs_xor_comm p1 p2

@[rocq_alias zero_slide]
theorem zero_slide (m : metadata) (tg : tag) (q : Iris.Std.Qp) (addr : val) :
    (live[m, tg, q] addr : iProp «Σ») ⊢
      (live[m, tg, q]
        (Val.subl addr (Vptrofs (Ptrofs.repr 0))) : iProp «Σ») := by
  iintro L
  iunfold is_alive in L
  ieval (rewrite [Seal.sealing_eq]) in L
  iapply (live_offset_exchage_rev addr m tg q (Ptrofs.repr 0))
  rw [show Ptrofs.repr 0 = Ptrofs.zero from rfl]
  iexact L

@[rocq_alias zero_slide_rev]
theorem zero_slide_rev (m : metadata) (tg : tag) (q : Iris.Std.Qp) (addr : val) :
    (live[m, tg, q]
      (Val.subl addr (Vptrofs (Ptrofs.repr 0))) : iProp «Σ») ⊢
      (live[m, tg, q] addr : iProp «Σ») := by
  iintro L
  ihave L := live_offset_exchage addr m tg q (Ptrofs.repr 0) $$ L
  iunfold is_alive
  ieval (rewrite [Seal.sealing_eq])
  rw [show Ptrofs.zero = Ptrofs.repr 0 from rfl]
  iexact L

@[rocq_alias p_i64]
theorem p_i64 (i : _root_.Int)
    (H : 0 ≤ i ∧ i < 18446744073709551616) :
    Ptrofs.to_int64 (Ptrofs.repr i) = Int64.repr i := by
  unfold Ptrofs.to_int64
  rw [Ptrofs.unsigned_repr]
  constructor
  · exact H.1
  · simp [Ptrofs.max_unsigned, wordMaxUnsigned, wordModulus,
      Ptrofs.wordsize, Archi.ptr64]
    omega

@[rocq_alias vlong_deen]
theorem vlong_deen (i : Int64.int) :
    decode_val Mint64 (encode_val Mint64 (Vlong i)) = Vlong i := by
  exact decode_encode_val_general (Vlong i) Mint64 Mint64

@[rocq_alias vptrofs_deen]
theorem vptrofs_deen (i : ptrofs) :
    decode_val Mptr (encode_val Mptr (Vptrofs i)) = Vptrofs i := by
  have H := decode_encode_val_general (Vptrofs i) Mptr Mptr
  simpa [Vptrofs, Mptr, Archi.ptr64, decode_encode_val] using H

@[rocq_alias archi_is_64]
theorem archi_is_64 (m : metadata) (tg : tag) (q : Iris.Std.Qp)
    (ptr : val) (ofs : ptrofs) :
    (live[m, tg, q] (Val.subl ptr (Vptrofs ofs)) : iProp «Σ») ⊢
      iprop(⌜Archi.ptr64 = true⌝) := by
  iintro _live
  ipure_intro
  simp [Archi.ptr64]

@[rocq_alias addl_then_subl]
theorem addl_then_subl (v : val) (i : Int64.int) :
    Val.subl (Val.addl v (Vlong i)) (Vlong i) =
      Val.addl v (Vlong Int64.zero) := by
  rw [Val.subl_addl_opp, Val.addl_assoc]
  simp [Val.addl, Int64.add_neg_zero]

@[rocq_alias null_ptrofs]
theorem null_ptrofs (ptr : ptrofs)
    (ARC : Archi.ptr64 = true)
    (NUL : Vptrofs ptr = Vnullptr) :
    ptr = Ptrofs.zero := by
  unfold Vptrofs Vnullptr at NUL
  rw [ARC] at NUL
  simp only [if_true] at NUL
  have H := congrArg (fun v : val => match v with
    | Vlong i => i
    | _ => Int64.zero) NUL
  have H := congrArg Ptrofs.of_int64 H
  rw [Ptrofs.of_int64_to_int64 ptr ARC] at H
  calc
    ptr = Ptrofs.of_int64 Int64.zero := H
    _ = Ptrofs.zero := by
      change Ptrofs.of_int64 (Int64.repr 0) = Ptrofs.repr 0
      apply word_ext
      simp only [Ptrofs.of_int64, Ptrofs.repr, wordRepr,
        Ptrofs.wordsize, Archi.ptr64, if_true]
      rw [Int64.unsigned_repr_eq]
      simp [Int64.modulus, wordModulus]

@[rocq_alias null_zero]
theorem null_zero (i : ptrofs) (H : Vptrofs i = Vnullptr) :
    i = Ptrofs.zero := by
  exact null_ptrofs i (by simp [Archi.ptr64]) H

@[rocq_alias empty_list_with_tl]
theorem empty_list_with_tl {A : Type} (l : List A) (x : A) :
    [] ≠ l ++ [x] := by
  simp

@[rocq_alias xorlist_expl_hd_prev_replace]
theorem xorlist_expl_hd_prev_replace (q : Iris.Std.Qp) (m_prev : metadata)
    (ms : List metadata) (hd_prev hd_prev' hd tl tl_next : val)
    (xs : List val) :
    (iprop((frag_explicit q (m_prev :: ms) hd_prev hd tl tl_next xs) ∗
      (hd_prev ≃[m_prev] hd_prev')) : iProp «Σ») ⊢
      frag_explicit q (m_prev :: ms) hd_prev' hd tl tl_next xs := by
  iintro ⟨frag, prv_eq⟩
  cases xs with
  | nil =>
      cases ms with
      | nil =>
          iunfold frag_explicit in frag
          icases frag with ⟨⟩
      | cons m_next ms =>
          cases ms with
          | nil =>
              iunfold frag_explicit in frag
              iunfold frag_explicit
              icases frag as ⟨hd_prev_tl, hd_tl_next⟩
              isplitl [prv_eq hd_prev_tl]
              · iapply (equiv_trans hd_prev' hd_prev tl m_prev)
                isplitl [prv_eq]
                · iapply (equiv_sym hd_prev hd_prev' m_prev)
                  iexact prv_eq
                · iexact hd_prev_tl
              · iexact hd_tl_next
          | cons m ms =>
              iunfold frag_explicit in frag
              icases frag with ⟨⟩
  | cons v xs =>
      cases v with
      | Vlong a =>
          cases ms with
          | nil =>
              iunfold frag_explicit in frag
              icases frag with ⟨⟩
          | cons m_hd ms =>
              iunfold frag_explicit in frag
              iunfold frag_explicit
              icases frag as (i_prev i_next)
                ⟨%sz_m_hd, hd_prev_i, hd_live, hd_point, frag⟩
              iexists i_prev, i_next
              iframe %sz_m_hd
              isplitl [prv_eq hd_prev_i]
              · iapply (equiv_trans hd_prev' hd_prev (Vptrofs i_prev) m_prev)
                isplitl [prv_eq]
                · iapply (equiv_sym hd_prev hd_prev' m_prev)
                  iexact prv_eq
                · iexact hd_prev_i
              · iframe
      | Vundef =>
          iunfold frag_explicit in frag
          icases frag with ⟨⟩
      | Vint i =>
          iunfold frag_explicit in frag
          icases frag with ⟨⟩
      | Vfloat f =>
          iunfold frag_explicit in frag
          icases frag with ⟨⟩
      | Vsingle f =>
          iunfold frag_explicit in frag
          icases frag with ⟨⟩
      | Vptr b ofs =>
          iunfold frag_explicit in frag
          icases frag with ⟨⟩

@[rocq_alias xorlist_expl_hd_replace]
theorem xorlist_expl_hd_replace (q : Iris.Std.Qp) (m_prev m_hd : metadata)
    (ms : List metadata) (hd_prev hd hd' tl tl_next : val)
    (xs : List val) :
    (iprop((frag_explicit q (m_prev :: m_hd :: ms)
        hd_prev hd tl tl_next xs) ∗ (hd ≃[m_hd] hd')) : iProp «Σ») ⊢
      frag_explicit q (m_prev :: m_hd :: ms)
        hd_prev hd' tl tl_next xs := by
  iintro ⟨frag, hd_eq⟩
  cases xs with
  | nil =>
      cases ms with
      | nil =>
          iunfold frag_explicit in frag
          iunfold frag_explicit
          icases frag as ⟨hd_prev_tl, hd_tl_next⟩
          isplitl [hd_prev_tl]
          · iexact hd_prev_tl
          · iapply (equiv_trans hd' hd tl_next m_hd)
            isplitl [hd_eq]
            · iapply (equiv_sym hd hd' m_hd)
              iexact hd_eq
            · iexact hd_tl_next
      | cons m ms =>
          iunfold frag_explicit in frag
          icases frag with ⟨⟩
  | cons v xs =>
      cases v with
      | Vlong a =>
          iunfold frag_explicit in frag
          iunfold frag_explicit
          icases frag as (i_prev i_next)
            ⟨%sz_m_hd, hd_prev_i, hd_live, hd_point, frag⟩
          ihave ⟨hd_eq_live, hd_eq_rest⟩ :=
            equiv_dup hd hd' m_hd $$ hd_eq
          ihave ⟨hd_eq_point, hd_eq_frag⟩ :=
            equiv_dup hd hd' m_hd $$ hd_eq_rest
          ihave hd'_live :=
            equiv_live_comm hd hd' Dynamic q m_hd $$ hd_eq_live hd_live
          ihave hd'_point :=
            equiv_point_comm hd hd' q m_hd
              (encode_val Mint64 (Vlong a) ++
                encode_val Mptr (Vptrofs (Ptrofs.xor i_prev i_next))) $$
              hd_eq_point hd_point
          iexists i_prev, i_next
          iframe %sz_m_hd
          isplitl [hd_prev_i]
          · iexact hd_prev_i
          · isplitl [hd'_live]
            · iexact hd'_live
            · isplitl [hd'_point]
              · iexact hd'_point
              · iapply (xorlist_expl_hd_prev_replace q m_hd ms hd hd'
                  (Vptrofs i_next) tl tl_next xs)
                isplitl [frag]
                · iexact frag
                · iexact hd_eq_frag
      | Vundef =>
          iunfold frag_explicit in frag
          icases frag with ⟨⟩
      | Vint i =>
          iunfold frag_explicit in frag
          icases frag with ⟨⟩
      | Vfloat f =>
          iunfold frag_explicit in frag
          icases frag with ⟨⟩
      | Vsingle f =>
          iunfold frag_explicit in frag
          icases frag with ⟨⟩
      | Vptr b ofs =>
          iunfold frag_explicit in frag
          icases frag with ⟨⟩

@[rocq_alias frag_expl_merge]
theorem frag_expl_merge (q : Iris.Std.Qp) (ms1 : List metadata)
    (m1 m2 : metadata) (ms2 : List metadata)
    (prv hd md1 md2 tl nxt : val) (xs1 xs2 : List val) :
    (iprop((frag_explicit q (ms1 ++ [m1, m2]) prv hd md1 md2 xs1) ∗
      (frag_explicit q (m1 :: m2 :: ms2) md1 md2 tl nxt xs2)) :
      iProp «Σ») ⊢
      frag_explicit q (ms1 ++ [m1, m2] ++ ms2)
        prv hd tl nxt (xs1 ++ xs2) := by
  induction xs1 generalizing ms1 prv hd with
  | nil =>
      iintro ⟨frag1, frag2⟩
      cases ms1 with
      | nil =>
          iunfold frag_explicit in frag1
          ieval (simp only [List.nil_append]) in frag1
          icases frag1 as ⟨prv_md1, hd_md2⟩
          ieval (simp only [List.nil_append, List.cons_append])
          iapply (xorlist_expl_hd_prev_replace q m1 (m2 :: ms2)
            md1 prv hd tl nxt xs2)
          isplitr [prv_md1]
          · iapply (xorlist_expl_hd_replace q m1 m2 ms2
              md1 md2 hd tl nxt xs2)
            isplitr [hd_md2]
            · iexact frag2
            · iapply (equiv_sym hd md2 m2)
              iexact hd_md2
          · iapply (equiv_sym prv md1 m1)
            iexact prv_md1
      | cons m ms1 =>
          cases ms1 with
          | nil =>
              iunfold frag_explicit in frag1
              icases frag1 with ⟨⟩
          | cons m0 ms1 =>
              cases hrest : ms1 ++ [m1, m2] with
              | nil =>
                  have Hne : ms1 ++ [m1, m2] ≠ [] := by simp
                  exact (Hne hrest).elim
              | cons m' ms' =>
                  iunfold frag_explicit in frag1
                  ieval (simp only [List.cons_append, hrest]) in frag1
                  icases frag1 with ⟨⟩
  | cons v xs1 IH =>
      iintro ⟨frag1, frag2⟩
      cases v with
      | Vlong a =>
          cases ms1 with
          | nil =>
              iunfold frag_explicit in frag1
              ieval (simp only [List.nil_append]) in frag1
              icases frag1 as (i_prev i_next)
                ⟨%sz_m1, prv_i, hd_live, hd_point, frag1⟩
              cases xs1 with
              | nil =>
                  iunfold frag_explicit in frag1
                  icases frag1 with ⟨⟩
              | cons v xs1 =>
                  cases v <;> iunfold frag_explicit in frag1 <;>
                    icases frag1 with ⟨⟩
          | cons m0 ms1 =>
              cases ms1 with
              | nil =>
                  iunfold frag_explicit in frag1
                  ieval (simp only [List.cons_append, List.nil_append]) in frag1
                  iunfold frag_explicit
                  ieval (simp only [List.cons_append, List.nil_append])
                  icases frag1 as (i_prev i_next)
                    ⟨%sz_m1, prv_i, hd_live, hd_point, frag1⟩
                  iexists i_prev, i_next
                  iframe %sz_m1
                  isplitl [prv_i]
                  · iexact prv_i
                  · isplitl [hd_live]
                    · iexact hd_live
                    · isplitl [hd_point]
                      · iexact hd_point
                      · have STEP := (IH (ms1 := []) (prv := hd)
                          (hd := Vptrofs i_next))
                        simp only [List.nil_append, List.cons_append] at STEP
                        iapply STEP
                        isplitl [frag1]
                        · iexact frag1
                        · iexact frag2
              | cons m_hd ms1 =>
                  iunfold frag_explicit in frag1
                  ieval (simp only [List.cons_append]) in frag1
                  iunfold frag_explicit
                  ieval (simp only [List.cons_append])
                  icases frag1 as (i_prev i_next)
                    ⟨%sz_m_hd, prv_i, hd_live, hd_point, frag1⟩
                  iexists i_prev, i_next
                  iframe %sz_m_hd
                  isplitl [prv_i]
                  · iexact prv_i
                  · isplitl [hd_live]
                    · iexact hd_live
                    · isplitl [hd_point]
                      · iexact hd_point
                      · have STEP := (IH (ms1 := m_hd :: ms1) (prv := hd)
                          (hd := Vptrofs i_next))
                        simp only [List.cons_append] at STEP
                        iapply STEP
                        isplitl [frag1]
                        · iexact frag1
                        · iexact frag2
      | Vundef =>
          iunfold frag_explicit in frag1
          icases frag1 with ⟨⟩
      | Vint i =>
          iunfold frag_explicit in frag1
          icases frag1 with ⟨⟩
      | Vfloat f =>
          iunfold frag_explicit in frag1
          icases frag1 with ⟨⟩
      | Vsingle f =>
          iunfold frag_explicit in frag1
          icases frag1 with ⟨⟩
      | Vptr b ofs =>
          iunfold frag_explicit in frag1
          icases frag1 with ⟨⟩

@[rocq_alias frag_prv_eq_refl]
theorem frag_prv_eq_refl (q : Iris.Std.Qp) (m_prv : metadata)
    (ms : List metadata) (prv hd tl nxt : val) (xs : List val) :
    (frag_explicit q (m_prv :: ms) prv hd tl nxt xs : iProp «Σ») ⊢
      iprop((frag_explicit q (m_prv :: ms) prv hd tl nxt xs) ∗
        (prv ≃[m_prv] prv)) := by
  iintro frag
  cases xs with
  | nil =>
      cases ms with
      | nil =>
          iunfold frag_explicit in frag
          icases frag with ⟨⟩
      | cons m_next ms =>
          cases ms with
          | nil =>
              iunfold frag_explicit in frag
              icases frag as ⟨prv_tl, hd_nxt⟩
              ihave ⟨prv_tl, prv_tl2⟩ :=
                equiv_dup prv tl m_prv $$ prv_tl
              isplitl [prv_tl hd_nxt]
              · iunfold frag_explicit
                isplitl [prv_tl]
                · iexact prv_tl
                · iexact hd_nxt
              · iapply (equiv_refl_equiv m_prv prv tl)
                iexact prv_tl2
          | cons m ms =>
              iunfold frag_explicit in frag
              icases frag with ⟨⟩
  | cons v xs =>
      cases v with
      | Vlong a =>
          cases ms with
          | nil =>
              iunfold frag_explicit in frag
              icases frag with ⟨⟩
          | cons m_hd ms =>
              iunfold frag_explicit in frag
              icases frag as (i_prev i_next)
                ⟨%sz_m_hd, prv_i, hd_live, hd_point, frag⟩
              ihave ⟨prv_i, prv_i2⟩ :=
                equiv_dup prv (Vptrofs i_prev) m_prv $$ prv_i
              isplitr [prv_i2]
              · iunfold frag_explicit
                iexists i_prev, i_next
                iframe %sz_m_hd
                iframe
              · iapply (equiv_refl_equiv m_prv prv (Vptrofs i_prev))
                iexact prv_i2
      | Vundef =>
          iunfold frag_explicit in frag
          icases frag with ⟨⟩
      | Vint i =>
          iunfold frag_explicit in frag
          icases frag with ⟨⟩
      | Vfloat f =>
          iunfold frag_explicit in frag
          icases frag with ⟨⟩
      | Vsingle f =>
          iunfold frag_explicit in frag
          icases frag with ⟨⟩
      | Vptr b ofs =>
          iunfold frag_explicit in frag
          icases frag with ⟨⟩

@[rocq_alias frag_hd_eq_refl]
theorem frag_hd_eq_refl (q : Iris.Std.Qp) (m_prv m_hd : metadata)
    (ms : List metadata) (prv hd tl nxt : val) (xs : List val) :
    (frag_explicit q (m_prv :: m_hd :: ms) prv hd tl nxt xs :
      iProp «Σ») ⊢
      iprop((frag_explicit q (m_prv :: m_hd :: ms) prv hd tl nxt xs) ∗
        (hd ≃[m_hd] hd)) := by
  iintro frag
  cases xs with
  | nil =>
      cases ms with
      | nil =>
          iunfold frag_explicit in frag
          icases frag as ⟨prv_tl, hd_nxt⟩
          ihave ⟨hd_nxt, hd_nxt2⟩ :=
            equiv_dup hd nxt m_hd $$ hd_nxt
          isplitl [prv_tl hd_nxt]
          · iunfold frag_explicit
            isplitl [prv_tl]
            · iexact prv_tl
            · iexact hd_nxt
          · iapply (equiv_refl_equiv m_hd hd nxt)
            iexact hd_nxt2
      | cons m ms =>
          iunfold frag_explicit in frag
          icases frag with ⟨⟩
  | cons v xs =>
      cases v with
      | Vlong a =>
          iunfold frag_explicit in frag
          icases frag as (i_prev i_next)
            ⟨%sz_m_hd, prv_i, hd_live, hd_point, frag⟩
          ihave ⟨frag, hd_eq⟩ := frag_prv_eq_refl q m_hd ms hd
            (Vptrofs i_next) tl nxt xs $$ frag
          isplitr [hd_eq]
          · iunfold frag_explicit
            iexists i_prev, i_next
            iframe %sz_m_hd
            iframe
          · iexact hd_eq
      | Vundef =>
          iunfold frag_explicit in frag
          icases frag with ⟨⟩
      | Vint i =>
          iunfold frag_explicit in frag
          icases frag with ⟨⟩
      | Vfloat f =>
          iunfold frag_explicit in frag
          icases frag with ⟨⟩
      | Vsingle f =>
          iunfold frag_explicit in frag
          icases frag with ⟨⟩
      | Vptr b ofs =>
          iunfold frag_explicit in frag
          icases frag with ⟨⟩

@[rocq_alias rev_frag_explicit]
theorem rev_frag_explicit (q : Iris.Std.Qp) (ms : List metadata)
    (hd_prev hd tl tl_next : val) (xs : List val) :
    (frag_explicit q ms hd_prev hd tl tl_next xs : iProp «Σ») ⊢
      frag_explicit q ms.reverse tl_next tl hd hd_prev xs.reverse := by
  induction xs generalizing ms hd_prev hd with
  | nil =>
      iintro frag
      cases ms with
      | nil =>
          iunfold frag_explicit in frag
          icases frag with ⟨⟩
      | cons m_prev ms =>
          cases ms with
          | nil =>
              iunfold frag_explicit in frag
              icases frag with ⟨⟩
          | cons m_next ms =>
              cases ms with
              | nil =>
                  iunfold frag_explicit in frag
                  icases frag as ⟨hd_prev_tl, hd_tl_next⟩
                  iunfold frag_explicit
                  ieval (simp only [List.reverse_cons, List.reverse_nil,
                    List.nil_append, List.cons_append])
                  isplitl [hd_tl_next]
                  · iapply (equiv_sym hd tl_next m_next)
                    iexact hd_tl_next
                  · iapply (equiv_sym hd_prev tl m_prev)
                    iexact hd_prev_tl
              | cons m ms =>
                  iunfold frag_explicit in frag
                  icases frag with ⟨⟩
  | cons v xs IH =>
      iintro frag
      cases v with
      | Vlong a =>
          cases ms with
          | nil =>
              iunfold frag_explicit in frag
              icases frag with ⟨⟩
          | cons m_prev ms =>
              cases ms with
              | nil =>
                  iunfold frag_explicit in frag
                  icases frag with ⟨⟩
              | cons m_hd ms =>
                  iunfold frag_explicit in frag
                  icases frag as (i_prev i_next)
                    ⟨%sz_m_hd, hd_prev_i, hd_live, hd_point, frag⟩
                  cases ms with
                  | nil =>
                      cases xs with
                      | nil =>
                          iunfold frag_explicit in frag
                          icases frag with ⟨⟩
                      | cons v xs =>
                          cases v <;> iunfold frag_explicit in frag <;>
                            icases frag with ⟨⟩
                  | cons m_next ms =>
                      ihave ⟨frag, hd_eq⟩ := frag_prv_eq_refl q m_hd
                        (m_next :: ms) hd (Vptrofs i_next) tl tl_next xs $$ frag
                      ihave ⟨frag, i_next_eq⟩ := frag_hd_eq_refl q m_hd
                        m_next ms hd (Vptrofs i_next) tl tl_next xs $$ frag
                      ihave frag := IH (ms := m_hd :: m_next :: ms)
                        (hd_prev := hd) (hd := Vptrofs i_next) $$ frag
                      ieval (simp only [List.reverse_cons, List.nil_append,
                        List.cons_append, List.append_assoc]) in frag
                      ihave frag2 :
                          (frag_explicit q [m_next, m_hd, m_prev]
                            (Vptrofs i_next) hd hd hd_prev [Vlong a] :
                            iProp «Σ») $$
                          [hd_prev_i hd_live hd_point hd_eq i_next_eq]
                      · iunfold frag_explicit
                        iexists i_next, i_prev
                        iframe %sz_m_hd
                        isplitl [i_next_eq]
                        · iexact i_next_eq
                        · isplitl [hd_live]
                          · iexact hd_live
                          · isplitl [hd_point]
                            · ieval (rewrite [Ptrofs.xor_commut i_next i_prev])
                              iexact hd_point
                            · iunfold frag_explicit
                              isplitl [hd_eq]
                              · iexact hd_eq
                              · iapply (equiv_sym hd_prev
                                  (Vptrofs i_prev) m_prev)
                                iexact hd_prev_i
                      ieval (simp only [List.reverse_cons,
                        List.nil_append, List.cons_append,
                        List.append_assoc])
                      have Hms :
                          ms.reverse ++ [m_next, m_hd, m_prev] =
                            (ms.reverse ++ [m_next, m_hd]) ++ [m_prev] := by
                        simp
                      ieval (rewrite [Hms])
                      iapply (frag_expl_merge q ms.reverse m_next m_hd
                        [m_prev] tl_next tl (Vptrofs i_next) hd hd hd_prev
                        xs.reverse [Vlong a])
                      isplitl [frag]
                      · iexact frag
                      · iexact frag2
      | Vundef =>
          iunfold frag_explicit in frag
          icases frag with ⟨⟩
      | Vint i =>
          iunfold frag_explicit in frag
          icases frag with ⟨⟩
      | Vfloat f =>
          iunfold frag_explicit in frag
          icases frag with ⟨⟩
      | Vsingle f =>
          iunfold frag_explicit in frag
          icases frag with ⟨⟩
      | Vptr b ofs =>
          iunfold frag_explicit in frag
          icases frag with ⟨⟩

@[rocq_alias xorlist_expl_tl_replace]
theorem xorlist_expl_tl_replace (q : Iris.Std.Qp) (m_tl m_next : metadata)
    (ms : List metadata) (hd_prev hd tl tl' tl_next : val)
    (xs : List val) :
    (iprop((frag_explicit q (ms ++ [m_tl, m_next])
        hd_prev hd tl tl_next xs) ∗ (tl ≃[m_tl] tl')) : iProp «Σ») ⊢
      frag_explicit q (ms ++ [m_tl, m_next])
        hd_prev hd tl' tl_next xs := by
  iintro ⟨frag, tl_eq⟩
  ihave frag := rev_frag_explicit q (ms ++ [m_tl, m_next])
    hd_prev hd tl tl_next xs $$ frag
  ieval (simp only [List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append]) in frag
  ihave H :
      (iprop((frag_explicit q (m_next :: m_tl :: ms.reverse)
        tl_next tl hd hd_prev xs.reverse) ∗ (tl ≃[m_tl] tl')) :
        iProp «Σ») $$ [frag tl_eq]
  · iframe
  ihave frag := xorlist_expl_hd_replace q m_next m_tl ms.reverse
    tl_next tl tl' hd hd_prev xs.reverse $$ H
  ihave frag := rev_frag_explicit q (m_next :: m_tl :: ms.reverse)
    tl_next tl' hd hd_prev xs.reverse $$ frag
  ieval (simp only [List.reverse_cons, List.reverse_reverse,
    List.nil_append, List.cons_append, List.append_assoc]) in frag
  iexact frag

end

end ClightPlus.XorList
