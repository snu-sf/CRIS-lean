/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Filter.CallFilter
public import CRIS.Filter.SysFilter
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Commutation of call and system filters

Lean port of `theories/filter/FilterComm.v`.
-/

namespace CRIS

open itreeS
open Iris.Std
open scoped PartialMap

universe g

variable {«Σ» : GRA.{g+1}}

@[rocq_alias cfilter_comm]
theorem cfilter_comm (bl : GSet String) (m : SMod.t.{g} «Σ») :
    SMod.filter (CFilter.msk_filter_out bl)
        (SMod.filter SFilter.msk_filter_out m) =
      SMod.filter SFilter.msk_filter_out
        (SMod.filter (CFilter.msk_filter_out bl) m) := by
  apply SMod.t_eq
  · rfl
  · apply Std.ExtTreeMap.ext_getElem?_iff.mpr
    intro fn
    unfold SMod.filter SMod.fnsems
    simp only [Std.ExtTreeMap.getElem?_map]
    cases hfn : (SMod.fnsems m)[fn]? with
    | none =>
        simp
    | some opt =>
        cases opt with
        | none =>
            simp
        | some x =>
            cases x with
            | mk msk p =>
                simp [SMod.filter_fnsem]
                funext X ev
                cases ev with
                | inl1 ag =>
                    simp only [msk_and, SFilter.msk_filter_out,
                      CFilter.msk_filter_out, msk_sys]
                    ac_rfl
                | inr1 rest =>
                    cases rest with
                    | inl1 c =>
                        cases c with
                        | Call fn0 arg0 =>
                            by_cases Hmem : fn0 ∈ bl <;>
                              cases Hmask :
                                msk Any.t.{g}
                                  (sum1.inr1 (sum1.inl1 (callE.Call fn0 arg0)) :
                                    crisE.{g} «Σ» Any.t.{g}) <;>
                              simp only [msk_and, SFilter.msk_filter_out,
                                CFilter.msk_filter_out, msk_sys, Hmem, Hmask] <;>
                              ac_rfl
                        | Spawn fn0 arg0 =>
                            by_cases Hmem : fn0 ∈ bl <;>
                              cases Hmask :
                                msk EventNat.{g}
                                  (sum1.inr1 (sum1.inl1 (callE.Spawn fn0 arg0)) :
                                    crisE.{g} «Σ» EventNat.{g}) <;>
                              simp only [msk_and, SFilter.msk_filter_out,
                                CFilter.msk_filter_out, msk_sys, Hmem, Hmask] <;>
                              ac_rfl
                        | Yield tid =>
                            simp only [msk_and, SFilter.msk_filter_out,
                              CFilter.msk_filter_out, msk_sys]
                            ac_rfl
                        | GetTid =>
                            simp only [msk_and, SFilter.msk_filter_out,
                              CFilter.msk_filter_out, msk_sys]
                            ac_rfl
                    | inr1 rest =>
                        cases rest with
                        | inl1 pg =>
                            simp only [msk_and, SFilter.msk_filter_out,
                              CFilter.msk_filter_out, msk_sys]
                            ac_rfl
                        | inr1 core =>
                            simp only [msk_and, SFilter.msk_filter_out,
                              CFilter.msk_filter_out, msk_sys]
                            ac_rfl
  · rfl

end CRIS
