/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Mem.ClightPlusMemHeader
public import ClightPlus.Mem.ClightPlusMemRA
public import ClightPlus.Mem.ClightPlusMemA
public import ClightPlus.ProofMode.CProofMode
public import ClightPlus.Examples.XorList.XorHeader
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Abstract xor-list module and representation predicates

Lean port of `examples/xorlist/XorA.v`.
-/

namespace ClightPlus.XorList

open CRIS itreeS
open Iris BI Iris.Std Iris.ProofMode
open Ctypes
open scoped itreeS.ITreeNotations

set_option linter.style.nameCheck false
set_option linter.unusedVariables false
set_option maxHeartbeats 10000000

noncomputable section

section PROP

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α]
variable [_crisG : crisG Γ «Σ» α β τ]
variable [_clightmemG : clightmemGS «Σ»]

@[rocq_alias vlist_delete_hd]
def vlist_delete_hd (l : List val) (default : val) : val × List val :=
  (List.headD l default, List.tail l)

@[rocq_alias vlist_delete_tl]
def vlist_delete_tl (l : List val) (default : val) : val × List val :=
  (List.getLastD l default, List.dropLast l)

def frag_xorlist (q : Iris.Std.Qp) (m_prev m_next : metadata)
    (hd_prev hd tl tl_next : val) (xs : List val) : iProp «Σ» :=
  match xs with
  | [] =>
      iprop((hd_prev ≃[m_prev] tl) ∗ (hd ≃[m_next] tl_next))
  | Vlong a :: xs' =>
      iprop(∃ i_prev i_next m_hd,
        ⌜m_hd.sz = size_chunk Mint64 + size_chunk Mptr⌝ ∗
        (hd_prev ≃[m_prev] Vptrofs i_prev) ∗
        (live[m_hd, Dynamic, q] hd) ∗
        (hd ↦[m_hd, q]
          (encode_val Mint64 (Vlong a) ++
            encode_val Mptr (Vptrofs (Ptrofs.xor i_prev i_next)))) ∗
        frag_xorlist q m_hd m_next hd (Vptrofs i_next) tl tl_next xs')
  | _ => iprop(False)
termination_by xs

attribute [rocq_alias frag_xorlist] frag_xorlist

@[rocq_alias unfold_frag_xorlist]
theorem unfold_frag_xorlist (q : Iris.Std.Qp) (m_prev m_next : metadata)
    (hd_prev hd tl tl_next : val) (xs : List val) :
    frag_xorlist q m_prev m_next hd_prev hd tl tl_next xs =
      (show iProp «Σ» from match xs with
      | [] =>
          iprop((hd_prev ≃[m_prev] tl) ∗ (hd ≃[m_next] tl_next))
      | Vlong a :: xs' =>
          iprop(∃ i_prev i_next m_hd,
            ⌜m_hd.sz = size_chunk Mint64 + size_chunk Mptr⌝ ∗
            (hd_prev ≃[m_prev] Vptrofs i_prev) ∗
            (live[m_hd, Dynamic, q] hd) ∗
            (hd ↦[m_hd, q]
              (encode_val Mint64 (Vlong a) ++
                encode_val Mptr (Vptrofs (Ptrofs.xor i_prev i_next)))) ∗
            frag_xorlist q m_hd m_next hd (Vptrofs i_next) tl tl_next xs')
      | _ => iprop(False)) := by
  rw [frag_xorlist.eq_def]

def frag_explicit (q : Iris.Std.Qp) (ms : List metadata)
    (hd_prev hd tl tl_next : val) (xs : List val) : iProp «Σ» :=
  match xs, ms with
  | [], [m_prev, m_next] =>
      iprop((hd_prev ≃[m_prev] tl) ∗ (hd ≃[m_next] tl_next))
  | Vlong a :: xs', m_prev :: m_hd :: ms' =>
      iprop(∃ i_prev i_next,
        ⌜m_hd.sz = size_chunk Mint64 + size_chunk Mptr⌝ ∗
        (hd_prev ≃[m_prev] Vptrofs i_prev) ∗
        (live[m_hd, Dynamic, q] hd) ∗
        (hd ↦[m_hd, q]
          (encode_val Mint64 (Vlong a) ++
            encode_val Mptr (Vptrofs (Ptrofs.xor i_prev i_next)))) ∗
        frag_explicit q (m_hd :: ms') hd (Vptrofs i_next) tl tl_next xs')
  | _, _ => iprop(False)
termination_by xs

attribute [rocq_alias frag_explicit] frag_explicit

@[rocq_alias unfold_frag_explicit]
theorem unfold_frag_explicit (q : Iris.Std.Qp) (ms : List metadata)
    (hd_prev hd tl tl_next : val) (xs : List val) :
    frag_explicit q ms hd_prev hd tl tl_next xs =
      (show iProp «Σ» from match xs, ms with
      | [], [m_prev, m_next] =>
          iprop((hd_prev ≃[m_prev] tl) ∗ (hd ≃[m_next] tl_next))
      | Vlong a :: xs', m_prev :: m_hd :: ms' =>
          iprop(∃ i_prev i_next,
            ⌜m_hd.sz = size_chunk Mint64 + size_chunk Mptr⌝ ∗
            (hd_prev ≃[m_prev] Vptrofs i_prev) ∗
            (live[m_hd, Dynamic, q] hd) ∗
            (hd ↦[m_hd, q]
              (encode_val Mint64 (Vlong a) ++
                encode_val Mptr (Vptrofs (Ptrofs.xor i_prev i_next)))) ∗
            frag_explicit q (m_hd :: ms') hd (Vptrofs i_next) tl tl_next xs')
      | _, _ => iprop(False)) := by
  rw [frag_explicit.eq_def]

@[rocq_alias frag_to_explicit]
theorem frag_to_explicit (q : Iris.Std.Qp) (m_prev m_next : metadata)
    (hd_prev hd tl tl_next : val) (xs : List val) :
    frag_xorlist («Σ» := «Σ») q m_prev m_next hd_prev hd tl tl_next xs ⊢
      iprop(∃ (ms : List metadata),
        frag_explicit q (m_prev :: ms ++ [m_next]) hd_prev hd tl tl_next xs) := by
  induction xs generalizing m_prev hd_prev hd with
  | nil =>
      rw [unfold_frag_xorlist]
      iintro frag
      iexists []
      rw [unfold_frag_explicit]
      simp only [List.cons_append, List.nil_append] at *
      iexact frag
  | cons v xs' IH =>
      cases v with
      | Vlong a =>
          rw [unfold_frag_xorlist]
          iintro frag
          icases frag as (i_prev i_next m_hd)
            ⟨%sz_m_hd, hd_prev_i, hd_live, hd_point, frag⟩
          ihave ⟨%ms, expl⟩ := IH $$ frag
          iexists m_hd :: ms
          iunfold frag_explicit
          ieval (simp)
          iexists i_prev, i_next
          iframe %sz_m_hd
          iframe
          simp only [List.cons_append] at *
          iexact expl
      | Vundef =>
          rw [unfold_frag_xorlist]
          iintro frag
          icases frag with ⟨⟩
      | Vint i =>
          rw [unfold_frag_xorlist]
          iintro frag
          icases frag with ⟨⟩
      | Vfloat f =>
          rw [unfold_frag_xorlist]
          iintro frag
          icases frag with ⟨⟩
      | Vsingle f =>
          rw [unfold_frag_xorlist]
          iintro frag
          icases frag with ⟨⟩
      | Vptr b ofs =>
          rw [unfold_frag_xorlist]
          iintro frag
          icases frag with ⟨⟩

@[rocq_alias explicit_to_frag]
theorem explicit_to_frag (q : Iris.Std.Qp) (ms : List metadata)
    (hd_prev hd tl tl_next : val) (xs : List val) :
    frag_explicit («Σ» := «Σ») q ms hd_prev hd tl tl_next xs ⊢
      iprop(∃ (m_prev : metadata) (ms' : List metadata) (m_next : metadata),
        ⌜ms = m_prev :: ms' ++ [m_next]⌝ ∗
          frag_xorlist q m_prev m_next hd_prev hd tl tl_next xs) := by
  induction xs generalizing hd_prev hd ms with
  | nil =>
      cases ms with
      | nil =>
          rw [unfold_frag_explicit]
          iintro expl
          icases expl with ⟨⟩
      | cons m ms =>
          cases ms with
          | nil =>
              rw [unfold_frag_explicit]
              iintro expl
              icases expl with ⟨⟩
          | cons m_next ms =>
              cases ms with
              | nil =>
                  rw [unfold_frag_explicit]
                  iintro expl
                  iexists m, [], m_next
                  isplitr
                  · ipure_intro
                    rfl
                  · iunfold frag_xorlist
                    iexact expl
              | cons m' ms =>
                  rw [unfold_frag_explicit]
                  iintro expl
                  icases expl with ⟨⟩
  | cons v xs' IH =>
      cases v with
      | Vlong a =>
          cases ms with
          | nil =>
              rw [unfold_frag_explicit]
              iintro expl
              icases expl with ⟨⟩
          | cons m_prev ms =>
              cases ms with
              | nil =>
                  rw [unfold_frag_explicit]
                  iintro expl
                  icases expl with ⟨⟩
              | cons m_hd ms =>
                  rw [unfold_frag_explicit]
                  iintro expl
                  icases expl as (i_prev i_next)
                    ⟨%sz_m_hd, hd_prev_i, hd_live, hd_point, expl⟩
                  ihave ⟨%m_hd', %ms', %m_next, ⟨%m_eq, frag⟩⟩ := IH $$ expl
                  injection m_eq with m_eq_hd m_eq_ms
                  subst m_hd'
                  iexists m_prev, m_hd :: ms', m_next
                  isplitr
                  · ipure_intro
                    simpa only [List.append] using!
                      congrArg (fun rest => m_prev :: m_hd :: rest) m_eq_ms
                  · iunfold frag_xorlist
                    iexists i_prev, i_next, m_hd
                    iframe %sz_m_hd
                    iframe
      | Vundef =>
          rw [unfold_frag_explicit]
          iintro expl
          icases expl with ⟨⟩
      | Vint i =>
          rw [unfold_frag_explicit]
          iintro expl
          icases expl with ⟨⟩
      | Vfloat f =>
          rw [unfold_frag_explicit]
          iintro expl
          icases expl with ⟨⟩
      | Vsingle f =>
          rw [unfold_frag_explicit]
          iintro expl
          icases expl with ⟨⟩
      | Vptr b ofs =>
          rw [unfold_frag_explicit]
          iintro expl
          icases expl with ⟨⟩

@[rocq_alias full_xorlist]
def full_xorlist (q : Iris.Std.Qp) (hd_hdl tl_hdl : val)
    (tg_hd_hdl tg_tl_hdl : tag) (xs : List val) : iProp «Σ» :=
  iprop(∃ m_hd_hdl m_tl_hdl hd tl ofs_hd_hdl ofs_tl_hdl,
    (hd_hdl ↦[m_hd_hdl, q] encode_val Mptr hd) ∗
    (live[m_hd_hdl, tg_hd_hdl, q] (Val.subl hd_hdl (Vptrofs ofs_hd_hdl))) ∗
    ⌜m_hd_hdl.sz = size_chunk Mptr ∧
      size_chunk Mptr ∣ Ptrofs.unsigned ofs_hd_hdl⌝ ∗
    (tl_hdl ↦[m_tl_hdl, q] encode_val Mptr tl) ∗
    (live[m_tl_hdl, tg_tl_hdl, q] (Val.subl tl_hdl (Vptrofs ofs_tl_hdl))) ∗
    ⌜m_tl_hdl.sz = size_chunk Mptr ∧
      size_chunk Mptr ∣ Ptrofs.unsigned ofs_tl_hdl⌝ ∗
    frag_xorlist q m_null m_null Vnullptr hd tl Vnullptr xs)

@[rocq_alias rev_xorlist]
theorem rev_xorlist (q : Iris.Std.Qp) (m_prev m_next : metadata)
    (hd_prev hd tl tl_next : val) (xs : List val) :
    frag_xorlist («Σ» := «Σ») q m_prev m_next hd_prev hd tl tl_next xs ⊢
      frag_xorlist q m_next m_prev tl_next tl hd hd_prev xs.reverse := by
  induction xs generalizing m_prev m_next hd_prev hd tl tl_next with
  | nil =>
      rw [unfold_frag_xorlist]
      simp only [List.reverse_nil]
      rw [unfold_frag_xorlist]
      iintro ⟨A, B⟩
      ihave A' := equiv_sym hd_prev tl m_prev $$ A
      ihave B' := equiv_sym hd tl_next m_next $$ B
      simp only
      iframe
  | cons v xs IH =>
      cases v with
      | Vlong a =>
          rw [unfold_frag_xorlist]
          iintro A
          icases A as (i_prev i_next m_hd) ⟨%H0, D, C, B, A⟩
          ihave A := IH $$ A
          icombine D C as DC
          icombine DC B as DCB
          icombine DCB A as REV
          irevert REV
          simp only [List.reverse_cons]
          generalize xs.reverse = l
          induction l generalizing m_next tl_next tl with
          | nil =>
              simp only [List.nil_append]
              rw [unfold_frag_xorlist]
              rw [unfold_frag_xorlist]
              simp only
              iintro ⟨⟨⟨#outer_eq, hd_live⟩, hd_point⟩,
                ⟨#front_eq, #back_eq⟩⟩
              ihave #back_sym := equiv_sym tl hd m_hd $$ back_eq
              ihave tl_live :=
                equiv_live_comm hd tl Dynamic q m_hd $$ back_sym hd_live
              ihave tl_point :=
                equiv_point_comm hd tl q m_hd
                  (encode_val Mint64 (Vlong a) ++
                    encode_val Mptr (Vptrofs (Ptrofs.xor i_prev i_next))) $$
                  back_sym hd_point
              ieval (rewrite [← Ptrofs.xor_commut i_next i_prev]) in tl_point
              ihave outer_sym :=
                equiv_sym hd_prev (Vptrofs i_prev) m_prev $$ outer_eq
              iexists i_next, i_prev, m_hd
              iframe %H0
              iunfold frag_xorlist
              iframe ∗ #
          | cons v l IHl =>
              cases v with
              | Vlong a0 =>
                  simp only [List.cons_append]
                  rw [unfold_frag_xorlist]
                  rw [unfold_frag_xorlist]
                  simp only
                  iintro ⟨⟨⟨outer_eq, hd_live⟩, hd_point⟩, frag⟩
                  icases frag as (i_prev0 i_next0 m_hd0)
                    ⟨%H1, G, D0, E, F⟩
                  have REV := Iris.BI.wand_entails (IHl m_hd0 (Vptrofs i_next0) tl)
                  ihave F' := REV $$ [$outer_eq $hd_live $hd_point $F]
                  iexists i_prev0, i_next0, m_hd0
                  iframe %H1
                  iframe
              | Vundef =>
                  rw [unfold_frag_xorlist]
                  simp only
                  iintro ⟨⟨⟨_outer_eq, _hd_live⟩, _hd_point⟩, frag⟩
                  icases frag with ⟨⟩
              | Vint i =>
                  rw [unfold_frag_xorlist]
                  simp only
                  iintro ⟨⟨⟨_outer_eq, _hd_live⟩, _hd_point⟩, frag⟩
                  icases frag with ⟨⟩
              | Vfloat f =>
                  rw [unfold_frag_xorlist]
                  simp only
                  iintro ⟨⟨⟨_outer_eq, _hd_live⟩, _hd_point⟩, frag⟩
                  icases frag with ⟨⟩
              | Vsingle f =>
                  rw [unfold_frag_xorlist]
                  simp only
                  iintro ⟨⟨⟨_outer_eq, _hd_live⟩, _hd_point⟩, frag⟩
                  icases frag with ⟨⟩
              | Vptr b ofs =>
                  rw [unfold_frag_xorlist]
                  simp only
                  iintro ⟨⟨⟨_outer_eq, _hd_live⟩, _hd_point⟩, frag⟩
                  icases frag with ⟨⟩
      | Vundef =>
          rw [unfold_frag_xorlist]
          iintro A
          icases A with ⟨⟩
      | Vint i =>
          rw [unfold_frag_xorlist]
          iintro A
          icases A with ⟨⟩
      | Vfloat f =>
          rw [unfold_frag_xorlist]
          iintro A
          icases A with ⟨⟩
      | Vsingle f =>
          rw [unfold_frag_xorlist]
          iintro A
          icases A with ⟨⟩
      | Vptr b ofs =>
          rw [unfold_frag_xorlist]
          iintro A
          icases A with ⟨⟩

@[rocq_alias xorlist_hd_deen]
theorem xorlist_hd_deen (q : Iris.Std.Qp) (m_prev m_next : metadata)
    (hd_prev hd tl tl_next : val) (xs : List val) :
    frag_xorlist («Σ» := «Σ») q m_prev m_next hd_prev hd tl tl_next xs ⊢
      iprop(⌜decode_val Mptr (encode_val Mptr hd) = hd⌝) := by
  cases xs with
  | nil =>
      rw [unfold_frag_xorlist]
      iintro ⟨_A, B⟩
      iapply (decode_encode_ptr_equiv hd m_next tl_next)
      iexact B
  | cons v xs =>
      cases v with
      | Vlong a =>
          rw [unfold_frag_xorlist]
          iintro A
          icases A as (_i_prev _i_next m_hd) ⟨_sz, _prev, A, _point, _frag⟩
          iapply (decode_encode_ptr_live hd m_hd Dynamic q)
          iexact A
      | Vundef =>
          rw [unfold_frag_xorlist]
          iintro A
          icases A with ⟨⟩
      | Vint i =>
          rw [unfold_frag_xorlist]
          iintro A
          icases A with ⟨⟩
      | Vfloat f =>
          rw [unfold_frag_xorlist]
          iintro A
          icases A with ⟨⟩
      | Vsingle f =>
          rw [unfold_frag_xorlist]
          iintro A
          icases A with ⟨⟩
      | Vptr b ofs =>
          rw [unfold_frag_xorlist]
          iintro A
          icases A with ⟨⟩

@[rocq_alias xorlist_hd_not_Vundef]
theorem xorlist_hd_not_Vundef (q : Iris.Std.Qp) (m_prev m_next : metadata)
    (hd_prev hd tl tl_next : val) (xs : List val) :
    frag_xorlist («Σ» := «Σ») q m_prev m_next hd_prev hd tl tl_next xs ⊢
      iprop(⌜hd ≠ Vundef⌝) := by
  cases xs with
  | nil =>
      rw [unfold_frag_xorlist]
      iintro ⟨_A, B⟩
      iapply (equiv_notundef hd tl_next m_next)
      iexact B
  | cons v xs =>
      cases v with
      | Vlong a =>
          rw [unfold_frag_xorlist]
          iintro A
          icases A as (_i_prev _i_next m_hd) ⟨_sz, _prev, A, _point, _frag⟩
          iapply (live_notundef hd m_hd Dynamic q)
          iexact A
      | Vundef =>
          rw [unfold_frag_xorlist]
          iintro A
          icases A with ⟨⟩
      | Vint i =>
          rw [unfold_frag_xorlist]
          iintro A
          icases A with ⟨⟩
      | Vfloat f =>
          rw [unfold_frag_xorlist]
          iintro A
          icases A with ⟨⟩
      | Vsingle f =>
          rw [unfold_frag_xorlist]
          iintro A
          icases A with ⟨⟩
      | Vptr b ofs =>
          rw [unfold_frag_xorlist]
          iintro A
          icases A with ⟨⟩

@[rocq_alias xorlist_tl_deen]
theorem xorlist_tl_deen (q : Iris.Std.Qp) (m_prev m_next : metadata)
    (hd_prev hd tl tl_next : val) (xs : List val) :
    frag_xorlist («Σ» := «Σ») q m_prev m_next hd_prev hd tl tl_next xs ⊢
      iprop(⌜decode_val Mptr (encode_val Mptr tl) = tl⌝) := by
  induction xs generalizing m_prev hd_prev hd with
  | nil =>
      rw [unfold_frag_xorlist]
      iintro ⟨A, _B⟩
      ihave A := equiv_sym hd_prev tl m_prev $$ A
      iapply (decode_encode_ptr_equiv tl m_prev hd_prev)
      iexact A
  | cons v xs IH =>
      cases v with
      | Vlong a =>
          rw [unfold_frag_xorlist]
          iintro A
          icases A as (_i_prev i_next m_hd) ⟨_sz, _prev, _live, _point, A⟩
          iapply (IH m_hd hd (Vptrofs i_next))
          iexact A
      | Vundef =>
          rw [unfold_frag_xorlist]
          iintro A
          icases A with ⟨⟩
      | Vint i =>
          rw [unfold_frag_xorlist]
          iintro A
          icases A with ⟨⟩
      | Vfloat f =>
          rw [unfold_frag_xorlist]
          iintro A
          icases A with ⟨⟩
      | Vsingle f =>
          rw [unfold_frag_xorlist]
          iintro A
          icases A with ⟨⟩
      | Vptr b ofs =>
          rw [unfold_frag_xorlist]
          iintro A
          icases A with ⟨⟩

@[rocq_alias xorlist_tl_not_Vundef]
theorem xorlist_tl_not_Vundef (q : Iris.Std.Qp) (m_prev m_next : metadata)
    (hd_prev hd tl tl_next : val) (xs : List val) :
    frag_xorlist («Σ» := «Σ») q m_prev m_next hd_prev hd tl tl_next xs ⊢
      iprop(⌜tl ≠ Vundef⌝) := by
  induction xs generalizing m_prev hd_prev hd with
  | nil =>
      rw [unfold_frag_xorlist]
      iintro ⟨A, _B⟩
      ihave A := equiv_sym hd_prev tl m_prev $$ A
      iapply (equiv_notundef tl hd_prev m_prev)
      iexact A
  | cons v xs IH =>
      cases v with
      | Vlong a =>
          rw [unfold_frag_xorlist]
          iintro A
          icases A as (_i_prev i_next m_hd) ⟨_sz, _prev, _live, _point, A⟩
          iapply (IH m_hd hd (Vptrofs i_next))
          iexact A
      | Vundef =>
          rw [unfold_frag_xorlist]
          iintro A
          icases A with ⟨⟩
      | Vint i =>
          rw [unfold_frag_xorlist]
          iintro A
          icases A with ⟨⟩
      | Vfloat f =>
          rw [unfold_frag_xorlist]
          iintro A
          icases A with ⟨⟩
      | Vsingle f =>
          rw [unfold_frag_xorlist]
          iintro A
          icases A with ⟨⟩
      | Vptr b ofs =>
          rw [unfold_frag_xorlist]
          iintro A
          icases A with ⟨⟩

@[rocq_alias xorlist_hd_prev_replace]
theorem xorlist_hd_prev_replace (q : Iris.Std.Qp) (m_prev m_next : metadata)
    (hd_prev hd_prev' hd tl tl_next : val) (xs : List val) :
    (iprop(frag_xorlist q m_prev m_next hd_prev hd tl tl_next xs ∗
      (hd_prev ≃[m_prev] hd_prev')) : iProp «Σ») ⊢
      frag_xorlist q m_prev m_next hd_prev' hd tl tl_next xs := by
  cases xs with
  | nil =>
      rw [unfold_frag_xorlist]
      rw [unfold_frag_xorlist]
      iintro ⟨⟨A, B⟩, C⟩
      ihave C := equiv_sym hd_prev hd_prev' m_prev $$ C
      icombine C A as CA
      ihave A := equiv_trans hd_prev' hd_prev tl m_prev $$ CA
      simp only
      iframe
  | cons v xs =>
      cases v with
      | Vlong a =>
          rw [unfold_frag_xorlist]
          rw [unfold_frag_xorlist]
          iintro ⟨A, B⟩
          icases A as (i_prev i_next m_hd) ⟨%H0, F, D, E, A⟩
          ihave B := equiv_sym hd_prev hd_prev' m_prev $$ B
          icombine B F as BF
          ihave F :=
            equiv_trans hd_prev' hd_prev (Vptrofs i_prev) m_prev $$ BF
          iexists i_prev, i_next, m_hd
          iframe %H0
          iframe
      | Vundef =>
          rw [unfold_frag_xorlist]
          iintro ⟨A, _B⟩
          icases A with ⟨⟩
      | Vint i =>
          rw [unfold_frag_xorlist]
          iintro ⟨A, _B⟩
          icases A with ⟨⟩
      | Vfloat f =>
          rw [unfold_frag_xorlist]
          iintro ⟨A, _B⟩
          icases A with ⟨⟩
      | Vsingle f =>
          rw [unfold_frag_xorlist]
          iintro ⟨A, _B⟩
          icases A with ⟨⟩
      | Vptr b ofs =>
          rw [unfold_frag_xorlist]
          iintro ⟨A, _B⟩
          icases A with ⟨⟩

@[rocq_alias xorlist_tl_next_replace]
theorem xorlist_tl_next_replace (q : Iris.Std.Qp) (m_prev m_next : metadata)
    (hd_prev tl_next' hd tl tl_next : val) (xs : List val) :
    (iprop(frag_xorlist q m_prev m_next hd_prev hd tl tl_next xs ∗
      (tl_next ≃[m_next] tl_next')) : iProp «Σ») ⊢
      frag_xorlist q m_prev m_next hd_prev hd tl tl_next' xs := by
  iintro ⟨A, B⟩
  ihave A := rev_xorlist q m_prev m_next hd_prev hd tl tl_next xs $$ A
  icombine A B as AB
  ihave A :=
    xorlist_hd_prev_replace q m_next m_prev tl_next tl_next' tl hd hd_prev xs.reverse $$ AB
  ihave A :=
    rev_xorlist q m_next m_prev tl_next' tl hd hd_prev xs.reverse $$ A
  ieval (simp only [List.reverse_reverse]) in A
  iexact A

end PROP

section SPEC

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α]
variable [_crisG : crisG Γ «Σ» α β τ]
variable [_clightmemG : clightmemGS «Σ»]

@[rocq_alias add_hd_spec]
def add_hd_spec : fspec.{0} «Σ» :=
  fspec_simple
    (X := val × val × tag × tag × int64 × List val)
    (fun (hd_handler, tl_handler, tg_hd_hdl, tg_tl_hdl, item, xs) =>
      ((fun varg : Any.t.{0} =>
        iprop(⌜varg = ((([hd_handler, tl_handler, Vlong item] : List val)↑) :
          Any.t.{0})⌝ ∗
          full_xorlist 1 hd_handler tl_handler tg_hd_hdl tg_tl_hdl xs)),
       (fun vret : Any.t.{0} =>
        iprop(⌜vret = ((Vundef↑) : Any.t.{0})⌝ ∗
          full_xorlist 1 hd_handler tl_handler tg_hd_hdl tg_tl_hdl
            (Vlong item :: xs)))))

@[rocq_alias add_tl_spec]
def add_tl_spec : fspec.{0} «Σ» :=
  fspec_simple
    (X := val × val × tag × tag × int64 × List val)
    (fun (hd_handler, tl_handler, tg_hd_hdl, tg_tl_hdl, item, xs) =>
      ((fun varg : Any.t.{0} =>
        iprop(⌜varg = ((([hd_handler, tl_handler, Vlong item] : List val)↑) :
          Any.t.{0})⌝ ∗
          full_xorlist 1 hd_handler tl_handler tg_hd_hdl tg_tl_hdl xs)),
       (fun vret : Any.t.{0} =>
        iprop(⌜vret = ((Vundef↑) : Any.t.{0})⌝ ∗
          full_xorlist 1 hd_handler tl_handler tg_hd_hdl tg_tl_hdl
            (xs ++ [Vlong item])))))

@[rocq_alias delete_hd_spec]
def delete_hd_spec : fspec.{0} «Σ» :=
  fspec_simple
    (X := val × val × tag × tag × List val)
    (fun (hd_handler, tl_handler, tg_hd_hdl, tg_tl_hdl, xs) =>
      ((fun varg : Any.t.{0} =>
        iprop(⌜varg = ((([hd_handler, tl_handler] : List val)↑) : Any.t.{0})⌝ ∗
          full_xorlist 1 hd_handler tl_handler tg_hd_hdl tg_tl_hdl xs)),
       (fun vret : Any.t.{0} =>
        let (item, xs') := vlist_delete_hd xs (Vlong Int64.zero)
        iprop(⌜vret = ((item↑) : Any.t.{0})⌝ ∗
          full_xorlist 1 hd_handler tl_handler tg_hd_hdl tg_tl_hdl xs'))))

@[rocq_alias delete_tl_spec]
def delete_tl_spec : fspec.{0} «Σ» :=
  fspec_simple
    (X := val × val × tag × tag × List val)
    (fun (hd_handler, tl_handler, tg_hd_hdl, tg_tl_hdl, xs) =>
      ((fun varg : Any.t.{0} =>
        iprop(⌜varg = ((([hd_handler, tl_handler] : List val)↑) : Any.t.{0})⌝ ∗
          full_xorlist 1 hd_handler tl_handler tg_hd_hdl tg_tl_hdl xs)),
       (fun vret : Any.t.{0} =>
        let (item, xs') := vlist_delete_tl xs (Vlong Int64.zero)
        iprop(⌜vret = ((item↑) : Any.t.{0})⌝ ∗
          full_xorlist 1 hd_handler tl_handler tg_hd_hdl tg_tl_hdl xs'))))

@[rocq_alias nth_vlist]
def nth_vlist (xs : List val) (index : int64) : val :=
  List.getD xs (Int64.unsigned index).toNat (Vlong (Int64.repr 0))

@[rocq_alias search_hd_spec]
def search_hd_spec : fspec.{0} «Σ» :=
  fspec_simple
    (X := Iris.Std.Qp × val × val × tag × tag × int64 × List val)
    (fun (q, hd_handler, tl_handler, tg_hd_hdl, tg_tl_hdl, index, xs) =>
      ((fun varg : Any.t.{0} =>
        iprop(⌜varg = ((([hd_handler, tl_handler, Vlong index] : List val)↑) :
          Any.t.{0})⌝ ∗
          full_xorlist q hd_handler tl_handler tg_hd_hdl tg_tl_hdl xs)),
       (fun vret : Any.t.{0} =>
        iprop(⌜vret = (((nth_vlist xs index)↑) : Any.t.{0})⌝ ∗
          full_xorlist q hd_handler tl_handler tg_hd_hdl tg_tl_hdl xs))))

@[rocq_alias Sp]
def Sp : alist String (fspec.{0} «Σ») :=
  [(XorName.add_hd.1, add_hd_spec),
   (XorName.add_tl.1, add_tl_spec),
   (XorName.delete_hd.1, delete_hd_spec),
   (XorName.delete_tl.1, delete_tl_spec)]

@[rocq_alias Sp_nodup]
theorem Sp_nodup : List.Nodup (List.map Prod.fst (Sp («Σ» := «Σ»))) := by
  unfold Sp XorName.add_hd XorName.add_tl XorName.delete_hd XorName.delete_tl fnsig
  prove_nodup

end SPEC

namespace XorA

section SMOD

variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α]
variable [_crisG : crisG Γ «Σ» α β τ]
variable [_clightmemG : clightmemGS «Σ»]

@[rocq_alias XorA.scopes]
def scopes : List String := []

@[rocq_alias XorA.fnsems]
def fnsems : fnsemmap.{0} «Σ» :=
  PartialMap.ofList
    [(fname.funid XorName.add_hd.1,
        some (msk_scp scopes msk_true,
          (fsp_some (add_hd_spec («Σ» := «Σ»)), fbody_trivial))),
     (fname.funid XorName.add_tl.1,
        some (msk_scp scopes msk_true,
          (fsp_some (add_tl_spec («Σ» := «Σ»)), fbody_trivial))),
     (fname.funid XorName.delete_hd.1,
        some (msk_scp scopes msk_true,
          (fsp_some (delete_hd_spec («Σ» := «Σ»)), fbody_trivial))),
     (fname.funid XorName.delete_tl.1,
        some (msk_scp scopes msk_true,
          (fsp_some (delete_tl_spec («Σ» := «Σ»)), fbody_trivial)))]

@[rocq_alias XorA.Mod]
def Mod : SMod.t.{0} «Σ» :=
  { scopes := scopes
    fnsems := fnsems («Σ» := «Σ»)
    initial_st := ∅
    sorted_scopes := List.Pairwise.nil
    well_scoped_fns := by
      intro fno x hx
      rw [lookup_omap_id] at hx
      cases hlookup : PartialMap.get? (fnsems («Σ» := «Σ»)) fno with
      | none => simp [hlookup] at hx
      | some opt =>
          cases opt with
          | none => simp [hlookup] at hx
          | some y =>
              simp [hlookup] at hx
              subst x
              have hmask : y.1 = msk_scp scopes msk_true := by
                unfold fnsems at hlookup
                rw [Iris.Std.LawfulPartialMap.ofList_cons,
                  Iris.Std.lookup_insert_Some] at hlookup
                rcases hlookup with ⟨_, hlookup⟩ | ⟨_, hlookup⟩
                · injection hlookup with hlookup
                  subst y
                  rfl
                rw [Iris.Std.LawfulPartialMap.ofList_cons,
                  Iris.Std.lookup_insert_Some] at hlookup
                rcases hlookup with ⟨_, hlookup⟩ | ⟨_, hlookup⟩
                · injection hlookup with hlookup
                  subst y
                  rfl
                rw [Iris.Std.LawfulPartialMap.ofList_cons,
                  Iris.Std.lookup_insert_Some] at hlookup
                rcases hlookup with ⟨_, hlookup⟩ | ⟨_, hlookup⟩
                · injection hlookup with hlookup
                  subst y
                  rfl
                rw [Iris.Std.LawfulPartialMap.ofList_cons,
                  Iris.Std.lookup_insert_Some] at hlookup
                rcases hlookup with ⟨_, hlookup⟩ | ⟨_, hlookup⟩
                · injection hlookup with hlookup
                  subst y
                  rfl
                change PartialMap.get? (∅ : fnsemmap.{0} «Σ») fno =
                  some (some y) at hlookup
                rw [Iris.Std.lookup_empty] at hlookup
                cases hlookup
              rw [hmask]
              constructor
              · intro k v hmaskEvent
                simp [msk_scp] at hmaskEvent
                exact of_decide_eq_true hmaskEvent
              · intro k hmaskEvent
                simp [msk_scp] at hmaskEvent
                exact of_decide_eq_true hmaskEvent
    well_scoped_init := by
      intro k hk
      change (PartialMap.get? (∅ : initMap.{0}) k).isSome = true at hk
      rw [Iris.Std.lookup_empty] at hk
      cases hk
    nodup_init := by
      intro _
      exact Iris.Std.map_Forall_empty _ }

@[rocq_alias XorA.InitCond]
def InitCond : iProp «Σ» := iprop(emp)

@[rocq_alias XorA.t]
def t (sp : specmap.{0} «Σ») : CRIS.Mod.t.{0} «Σ» :=
  SMod.to_mod (Γ := Γ) (α := α) (β := β) sp (Mod («Σ» := «Σ»))

end SMOD

end XorA

end

end ClightPlus.XorList
