import CRIS.Library.Scheduler.LocalWInv

namespace CRIS

open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode

universe g
variable {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+1}}
variable [hsub : subHG Γ «Σ»] [hinv : invGS Γ «Σ» α]
variable [hcris : crisG Γ «Σ» α β τ]
variable [hlocal : localWInvGS Γ «Σ» α β τ]

-- Explicitly framing the supplied local world fixes its initially unknown masks.
example (n m : level) (N : Namespace) (E Ew : CoPset)
    (p : GTerm.t α n) [hopen : LocalInvOpen n m N E Ew] :
    local_inv (hlocal := hlocal) N p ⊢ local_winv (hlocal := hlocal) m Ew E -∗
      local_winv (hlocal := hlocal) m Ew E := by
  iintro #Hinv Hlw
  iinv Hinv $$ [$Hlw] with ⟨HP, Hlw⟩ Hclose
  iapply Hclose $$ HP Hlw

-- In the absence of a LocalInvOpen hypothesis, use the level and mask
-- assumptions. iinv by namespace must select the local invariant.
example (n m : level) (N : Namespace) (E Ew : CoPset)
    (p : GTerm.t α n) (Hlt : n < m) (HNE : (↑N : CoPset) ⊆ E) (HEw : E ⊆ Ew) :
    local_inv (hlocal := hlocal) N p ⊢ local_winv (hlocal := hlocal) m Ew E -∗
      local_winv (hlocal := hlocal) m Ew E := by
  iintro #Hinv Hlw
  iinv N with ⟨HP, Hlw⟩ Hclose
  iapply Hclose $$ HP Hlw

-- Numeral levels demand arithmetic. Removing a distinct sibling tests
-- solve_ndisj and SLRed must expose the syntactic pure fact as an Iris pure.
example (N : Namespace) (P : Prop) :
    local_inv (hlocal := hlocal) (N.@"left")
      (SPropBi.syn_pure (τ := τ) (n := 0) P) ⊢
    local_winv (hlocal := hlocal) 1 ⊤ ((↑N : CoPset) \ ↑(N.@"right")) -∗
      ⌜P⌝ ∗ local_winv (hlocal := hlocal) 1 ⊤ ((↑N : CoPset) \ ↑(N.@"right")) := by
  iintro #Hinv Hlw
  iinv Hinv with ⟨%HP, Hlw⟩ Hclose
  isplitl []
  · ipure_intro
    exact HP
  iapply Hclose $$ [#] Hlw
  ipure_intro
  exact HP

-- Mask inclusion beyond namespace rules uses the set_solver fallback.
example (N : Namespace) (E S : CoPset) (HNE : (↑N : CoPset) ⊆ S)
    (HSE : S ⊆ E) (p : GTerm.t α 0) :
    local_inv (hlocal := hlocal) N p ⊢ local_winv (hlocal := hlocal) 1 ⊤ E -∗
      local_winv (hlocal := hlocal) 1 ⊤ E := by
  iintro #Hinv Hlw
  iinv Hinv with ⟨HP, Hlw⟩ Hclose
  iapply Hclose $$ HP Hlw

-- The hint cannot open an invariant at its own level.
example (N : Namespace) (p : GTerm.t α 1) :
    local_inv (hlocal := hlocal) N p ⊢ local_winv (hlocal := hlocal) 1 ⊤ ⊤ -∗
      local_winv (hlocal := hlocal) 1 ⊤ ⊤ := by
  iintro #Hinv Hlw
  fail_if_success iinv Hinv with ⟨HP, Hlw⟩ Hclose
  iexact Hlw

-- Failing the namespace side condition must not consume the local world.
example (N : Namespace) (p : GTerm.t α 0) :
    local_inv (hlocal := hlocal) N p ⊢ local_winv (hlocal := hlocal) 1 ⊤ ∅ -∗
      local_winv (hlocal := hlocal) 1 ⊤ ∅ := by
  iintro #Hinv Hlw
  fail_if_success iinv Hinv with ⟨HP, Hlw⟩ Hclose
  iexact Hlw

-- Even a full enabled mask must be contained in the world mask.
example (N : Namespace) (p : GTerm.t α 0) :
    local_inv (hlocal := hlocal) N p ⊢ local_winv (hlocal := hlocal) 1 ∅ ⊤ -∗
      local_winv (hlocal := hlocal) 1 ∅ ⊤ := by
  iintro #Hinv Hlw
  fail_if_success iinv Hinv with ⟨HP, Hlw⟩ Hclose
  iexact Hlw

-- Syntactic local ownership reduces via the explicit camera-equality witness.
example [hsyn : localWInvSynGS Γ «Σ» α β τ] (n : level) (N : Namespace)
    (p : GTerm.t α n) :
    SLRed (β := β) n (syn_local_inv (hsyn := hsyn) N p)
      (local_inv (hlocal := hlocal) N p) := inferInstance

-- An explicit SLRed premise determines the body before the identity fallback.
example {n : level} (N : Namespace) (p : GTerm.t α n) (P : iProp «Σ»)
    [SLRed (β := β) n p P] :
    local_inv (hlocal := hlocal) N p ⊢ local_winv (hlocal := hlocal) (n + 1) ⊤ ⊤ -∗
      P ∗ local_winv (hlocal := hlocal) (n + 1) ⊤ (⊤ \ ↑N) := by
  iintro #Hinv Hlw
  iinv Hinv with ⟨HP, Hlw⟩ Hclose
  isplitl [HP]
  · iexact HP
  iexact Hlw

-- The world mask need not be top. Final set_solver proves transitivity.
example (N : Namespace) (E S Ew : CoPset) (HNE : (↑N : CoPset) ⊆ E)
    (HES : E ⊆ S) (HSw : S ⊆ Ew) (p : GTerm.t α 0) :
    local_inv (hlocal := hlocal) N p ⊢ local_winv (hlocal := hlocal) 1 Ew E -∗
      local_winv (hlocal := hlocal) 1 Ew E := by
  iintro #Hinv Hlw
  iinv Hinv with ⟨HP, Hlw⟩ Hclose
  iapply Hclose $$ HP Hlw

end CRIS
