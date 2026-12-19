/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import CRIS.Filter.CallFilter
import CRIS.ProofMode.HNormInstances
import CRIS.ProofMode.HNorm

namespace CRIS.Test.MaskNormalization

open Iris.Std itreeS

variable {«Σ» : GRA.{g+1}}

-- A symbolic first scope permits reads through the actual sandbox reducer.
example (k : key) (xs : List String) (K : Any.t.{g} → itree (crisE.{g} «Σ») Nat) :
    SB.sandbox (msk_scp (k.scope :: xs) msk_true)
      (Vis (subevent (E := pgE.{g}) (F := crisE.{g} «Σ») _ (pgE.SGet k)) K) =
    Vis (subevent (E := pgE.{g}) (F := crisE.{g} «Σ») _ (pgE.SGet k))
      (fun a => SB.sandbox (msk_scp (k.scope :: xs) msk_true) (K a)) := by
  _hnorm_itr

-- A key constructed by sf still exposes its symbolic scope on the write arm.
example (s f : String) (v : Any.t.{g}) (xs : List String) :
    HNormBool (msk_scp (s :: xs) (msk_true («Σ» := «Σ»)) _
      (subevent (E := pgE.{g}) (F := crisE.{g} «Σ») _ (pgE.SPut (sf s f) v))) true := by
  infer_instance

-- The raw event representation must reduce identically.
example (k : key) (xs : List String) :
    HNormBool (msk_scp (k.scope :: xs) (msk_true («Σ» := «Σ»)) _
      (sum1.inr1 (sum1.inr1 (sum1.inl1 (pgE.SGet k))))) true := by
  infer_instance

-- Call-filter membership is solved structurally, with an unknown left operand.
example (n : String) (arg : Any.t.{g}) (x : GSet String)
    (K : Any.t.{g} → itree (crisE.{g} «Σ») Nat) :
    SB.sandbox (CFilter.msk_filter_in (x ∪ {n}) msk_true)
      (Vis (subevent (E := callE.{g}) (F := crisE.{g} «Σ») _ (callE.Call n arg)) K) =
    Vis (subevent (E := callE.{g}) (F := crisE.{g} «Σ») _ (callE.Call n arg))
      (fun a => SB.sandbox (CFilter.msk_filter_in (x ∪ {n}) msk_true) (K a)) := by
  _hnorm_itr

-- A raw spawn passes through the outer scope mask and the inner call filter.
example (n : String) (arg : Any.t.{g}) (x : GSet String) (scp : List String) :
    HNormBool (msk_scp scp (CFilter.msk_filter_in ({n} ∪ x) (msk_true («Σ» := «Σ»)))
      _ (sum1.inr1 (sum1.inl1 (callE.Spawn n arg)))) true := by
  infer_instance

-- Unknown membership cannot justify a mask pass.
example (n : String) (arg : Any.t.{g}) (x : GSet String) :
    let b := CFilter.msk_filter_in x (msk_true («Σ» := «Σ»)) _
      (subevent (E := callE.{g}) (F := crisE.{g} «Σ») _ (callE.Call n arg))
    HNormBool b b := by
  fail_if_success
    have : HNormBool (CFilter.msk_filter_in x (msk_true («Σ» := «Σ»)) _
      (subevent (E := callE.{g}) (F := crisE.{g} «Σ») _ (callE.Call n arg))) true :=
      inferInstance
  exact ⟨rfl⟩

end CRIS.Test.MaskNormalization
