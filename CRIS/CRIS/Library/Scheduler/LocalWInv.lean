/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Common.ConcRA
public import CRIS.IrisCompat.Std.NamespaceSolver
public import CRIS.IrisCompat.Std.SetSolver
public meta import Iris.Std.RocqPorting
public meta import Iris.ProofMode.SolveSideCondition

@[expose] public section

/-! # Local world invariants

Port of `library/scheduler/LocalWInv.v`. The local world has fresh ghost names,
uses the existing cameras, and carries its enabled mask explicitly.

Rocq to Lean mapping for the opening hint and proof mode instances

* `Global Hint Extern 1 (LocalInvOpen ...)` → `solveLocalInvOpen` in the
  Iris typeclass search. `red; split` uses `constructor` and `refine`.
* `assumption` → `assumption`, `cbv; lia` → `unfold level at *; omega`.
* `solve_ndisj` → `solve_ndisj`. The final `set_solver` uses `assumption`
  and `CoPset.subseteq_top` for the two base cases missing from Lean's
  `set_solver`, then the existing set solver.
* `IntoInv`, `Frame`, `ElimInv` → Iris proof mode instances with the
  corresponding names. `iInv` → `iinv`, `rewrite sl_red` → `rw [hred.sl_red.to_eq]`.
  `elimLocalInv` and `frameLocalInv` preserve output inference and priority
  in Iris's tactic-based instance search.
-/

namespace CRIS

open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode

noncomputable section

universe g

variable {Γ : HRA.{g+1}} {«Σ» : GRA.{g+1}} {α : GAT.t.{g+1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+1}}
variable [hsub : subHG Γ «Σ»] [hinv : invGS Γ «Σ» α]
variable [hcris : crisG Γ «Σ» α β τ]

@[rocq_alias localWInvGS]
class localWInvGS (Γ : HRA.{g+1}) («Σ» : GRA.{g+1}) (α : GAT.t.{g+1})
    (β : GATIntp.t (iProp «Σ») α) (τ : TypG.t.{g+1})
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ] where
  local_winv_enabled_name : GName
  local_winv_invariant_name : GName

variable [hlocal : localWInvGS Γ «Σ» α β τ]

@[instance_reducible, rocq_alias local_winv_invGpreS]
def local_winv_invGpreS : invGpreS Γ «Σ» α :=
  ⟨hinv.invGpreS_E, hinv.invGpreS_I⟩

@[instance_reducible, rocq_alias local_winv_invGS]
def local_winv_invGS : invGS Γ «Σ» α :=
  { toinvGpreS := local_winv_invGpreS
    enabled_name := hlocal.local_winv_enabled_name
    invariant_name := hlocal.local_winv_invariant_name }

@[rocq_alias localWInvSynGS]
class localWInvSynGS (Γ : HRA.{g+1}) («Σ» : GRA.{g+1}) (α : GAT.t.{g+1})
    (β : GATIntp.t (iProp «Σ») α) (τ : TypG.t.{g+1})
    [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ] [localWInvGS Γ «Σ» α β τ] where
  local_winv_ownI_inG : inG (OwnIRA α) Γ.toGRA
  local_winv_ownI_inG_eq :
    in_subG_general Γ «Σ» (hMΓ := local_winv_ownI_inG) =
      (local_winv_invGpreS (Γ := Γ) («Σ» := «Σ») (α := α)).invGpreS_I

@[rocq_alias LocalInvOpen, ipm_class]
class LocalInvOpen (n m : level) (N : Namespace) (E Ew : CoPset) : Prop where
  local_inv_open : n < m ∧ (↑N : CoPset) ⊆ E ∧ E ⊆ Ew

@[rocq_alias local_ownE]
def local_ownE (E : CoPset) : iProp «Σ» :=
  ownE (iG := local_winv_invGS (hlocal := hlocal)) E

@[rocq_alias local_wsats]
def local_wsats (m : level) (E : CoPset) : iProp «Σ» :=
  wsats (iG := local_winv_invGS (hlocal := hlocal)) (β := β) m E

@[rocq_alias local_winv]
def local_winv (m : level) (Ew E : CoPset) : iProp «Σ» :=
  iprop(local_ownE (hlocal := hlocal) E ∗ local_wsats (hlocal := hlocal) m Ew)

@[rocq_alias local_inv]
def local_inv {n : level} (N : Namespace) (p : GTerm.t α n) : iProp «Σ» :=
  @inv «Σ» α Γ hsub (local_winv_invGS (hlocal := hlocal)) n N p

section Syntax

variable [hsyn : localWInvSynGS Γ «Σ» α β τ]

@[rocq_alias syn_local_inv]
def syn_local_inv {n : level} (N : Namespace) (p : GTerm.t α n) : GTerm.t α n :=
  SPropBi.syn_exist (τ := τ) (T := (ST.t : SAT.t.{g+1}))
    (ST.type.baseT (ULift.{g, 0} Pos))
    (fun i =>
      SPropBi.syn_and (τ := τ)
        (SPropBi.syn_pure (τ := τ) (i.down.down ∈ (nclose N : CoPset)))
        (SPropiProp.syn_own (Γ := Γ) (INM := hsyn.local_winv_ownI_inG)
          hlocal.local_winv_invariant_name (ownIR i.down.down p)))

@[rocq_alias SLRed_local_inv]
instance SLRed_local_inv {n : level} (N : Namespace) (p : GTerm.t α n) :
    SLRed (β := β) n (syn_local_inv (hsyn := hsyn) N p)
      (local_inv (hlocal := hlocal) N p) := by
  let iG := local_winv_invGS (hlocal := hlocal)
  unfold syn_local_inv local_inv
  rw [@inv_eq «Σ» α Γ hsub iG n]
  unfold inv_def
  let atom := fun i => SPropiProp.syn_own (Γ := Γ) (α := α) (n := n)
    (INM := hsyn.local_winv_ownI_inG) hlocal.local_winv_invariant_name (ownIR i p)
  have hAtom : ∀ i, SLRed (β := β) n (atom i) (ownI (iG := iG) i p) := by
    intro i
    unfold ownI
    have heq : in_subG_general Γ «Σ» (hMΓ := hsyn.local_winv_ownI_inG) = iG.invGpreS_I :=
      hsyn.local_winv_ownI_inG_eq
    rw [← heq]
    exact SPropiProp.own_red (Γ := Γ) (α := α) (β := β)
      (INM := hsyn.local_winv_ownI_inG) n hlocal.local_winv_invariant_name (ownIR i p)
  have hf : ∀ i : ULift.{g+1, g} (ULift.{g, 0} Pos),
      SLRed (β := β) n
        (SPropBi.syn_and (τ := τ)
          (SPropBi.syn_pure (τ := τ) (i.down.down ∈ nclose N)) (atom i.down.down))
        (iprop(⌜i.down.down ∈ nclose N⌝ ∧ ownI (iG := iG) i.down.down p) : iProp «Σ») := by
    intro i
    infer_instance
  refine ⟨?_⟩
  exact ((SPropBi.exist_red_ST (τ' := τ) (α' := α) (PROP' := iProp «Σ») (β' := β)
    n (A := ST.type.baseT (ULift.{g, 0} Pos))
    (fun i => SPropBi.syn_and (τ := τ)
      (SPropBi.syn_pure (τ := τ) (i.down.down ∈ nclose N)) (atom i.down.down))
    (fun i => iprop(⌜i.down.down ∈ nclose N⌝ ∧ ownI (iG := iG) i.down.down p))).sl_red).trans
    ⟨BI.exists_elim (fun i : ULift.{g+1, g} (ULift.{g, 0} Pos) =>
      BI.exists_intro
        (Ψ := fun i : Pos => iprop(⌜i ∈ nclose N⌝ ∧ ownI (iG := iG) i p))
        i.down.down),
     BI.exists_elim (fun i : Pos =>
      BI.exists_intro
        (Ψ := fun i : ULift.{g+1, g} (ULift.{g, 0} Pos) =>
          iprop(⌜i.down.down ∈ nclose N⌝ ∧ ownI (iG := iG) i.down.down p))
        (ULift.up (ULift.up i)))⟩

end Syntax

@[rocq_alias local_inv_persistent]
instance local_inv_persistent {n : level} (N : Namespace) (p : GTerm.t α n) :
    Persistent (local_inv (hlocal := hlocal) N p) :=
  inv_persistent (iG := local_winv_invGS (hlocal := hlocal)) N p

@[rocq_alias local_winv_ownE_subset]
theorem local_winv_ownE_subset (m : level) (Ew E E' : CoPset) (Hsub : E' ⊆ E) :
    local_winv (hlocal := hlocal) m Ew E ⊢ local_ownE (hlocal := hlocal) E' ∗
      (local_ownE (hlocal := hlocal) E' -∗ local_winv (hlocal := hlocal) m Ew E) := by
  unfold local_winv local_ownE
  iintro ⟨HE, HW⟩
  icases (ownE_subset (iG := local_winv_invGS (hlocal := hlocal)) E' E Hsub) $$ HE
    with ⟨HE', Hclose⟩
  isplitl [HE']
  · iexact HE'
  iintro HE'
  isplitl [Hclose HE']
  · iapply Hclose
    iexact HE'
  iexact HW

@[rocq_alias local_inv_alloc]
theorem local_inv_alloc {n : level} (p : GTerm.t α n) (m : level) (Ew E : CoPset)
    (N : Namespace) (Hlt : n < m) (HNw : (↑N : CoPset) ⊆ Ew) (_HNe : (↑N : CoPset) ⊆ E) :
    GTermSem.t (β := β) n p ⊢ local_winv (hlocal := hlocal) m Ew E -∗
      |==> (local_inv (hlocal := hlocal) N p ∗ local_winv (hlocal := hlocal) m Ew E) := by
  let iG := local_winv_invGS (hlocal := hlocal)
  unfold local_inv local_winv local_wsats wsats
  rw [@inv_eq «Σ» α Γ hsub iG n]
  unfold inv_def
  iintro HP ⟨HE, Hauth, Hwsatl⟩
  icases (wsatl_acc (iG := iG) (β := β) n m Ew Hlt).mp $$ Hwsatl
    with ⟨Hwsat, Hwsatl_close⟩
  have Hinf : LawfulSet.setInfinite (S := CoPset) (↑N) := by
    rw [← not_isFinite_setInfinite]
    exact nclose_not_finite N
  icombine Hwsat HP as Halloc
  imod (wsat_ownI_alloc (iG := iG) (β := β) Ew (↑N) p Hinf HNw) $$ Halloc
    with ⟨⟨%i, %Hi, Hinv⟩, Hwsat⟩
  imodintro
  isplitl [Hinv]
  · iexists i
    isplitl []
    · ipure_intro
      exact Hi
    iexact Hinv
  isplitl [HE]
  · iexact HE
  isplitl [Hauth]
  · iexact Hauth
  iapply Hwsatl_close
  iexact Hwsat

@[rocq_alias local_inv_acc]
theorem local_inv_acc {n : level} (m : level) (Ew E : CoPset) (N : Namespace)
    (p : GTerm.t α n) (Hlt : n < m) (HNE : (↑N : CoPset) ⊆ E) (HEw : E ⊆ Ew) :
    local_inv (hlocal := hlocal) N p ⊢ local_winv (hlocal := hlocal) m Ew E -∗
      GTermSem.t (β := β) n p ∗ local_winv (hlocal := hlocal) m Ew (E \ ↑N) ∗
      (GTermSem.t (β := β) n p -∗ local_winv (hlocal := hlocal) m Ew (E \ ↑N) -∗
        local_winv (hlocal := hlocal) m Ew E) := by
  let iG := local_winv_invGS (hlocal := hlocal)
  unfold local_inv local_winv local_ownE local_wsats wsats
  rw [@inv_eq «Σ» α Γ hsub iG n]
  unfold inv_def
  iintro ⟨%i, %Hi, #HownI⟩ ⟨HE, Hauth, Hwsatl⟩
  have HiEw : i ∈ Ew := HEw i (HNE i Hi)
  icases (wsatl_acc (iG := iG) (β := β) n m Ew Hlt).mp $$ Hwsatl
    with ⟨Hwsat, Hwsatl_close⟩
  have hsplit : ownE (iG := iG) E =
      iprop(ownE (iG := iG) (↑N) ∗ ownE (iG := iG) (E \ ↑N)) := by
    rw [show ownE (iG := iG) E = ownE (iG := iG) (↑N ∪ (E \ ↑N)) by
      rw [LawfulSet.subset_union_diff HNE]]
    exact ownE_op (iG := iG) (↑N) (E \ ↑N) LawfulSet.disjoint_diff_right
  have hsplit' : ownE (iG := iG) E ⊢
      ownE (iG := iG) (↑N) ∗ ownE (iG := iG) (E \ ↑N) := by rw [hsplit]
  icases hsplit' $$ HE with ⟨HN, HEout⟩
  have HiN : ({i} : CoPset) ⊆ (↑N : CoPset) := by
    intro j Hj
    rw [CoPset.in_singleton] at Hj
    exact Hj.symm ▸ Hi
  icases (ownE_subset (iG := iG) {i} (↑N) HiN) $$ HN with ⟨HiE, HNclose⟩
  icombine HownI Hwsat HiE as Hopen
  icases (wsat_ownI_open (iG := iG) (β := β) i Ew p HiEw) $$ Hopen
    with ⟨HP, Hwsat, HD⟩
  isplitl [HP]
  · iexact HP
  isplitl [HEout Hauth Hwsat Hwsatl_close]
  · isplitl [HEout]
    · iexact HEout
    isplitl [Hauth]
    · iexact Hauth
    iapply Hwsatl_close
    iexact Hwsat
  iintro HP ⟨HE', Hauth, Hwsatl⟩
  icases (wsatl_acc (iG := iG) (β := β) n m Ew Hlt).mp $$ Hwsatl
    with ⟨Hwsat, Hwsatl_close⟩
  icombine Hwsat HP HD as Hclose
  icases (wsat_ownI_close (iG := iG) (β := β) Ew i p HiEw) $$ Hclose
    with ⟨Hwsat, HiE⟩
  isplitl [HiE HNclose HE']
  · rw [hsplit]
    isplitl [HiE HNclose]
    · iapply HNclose
      iexact HiE
    iexact HE'
  isplitl [Hauth]
  · iexact Hauth
  iapply Hwsatl_close
  iexact Hwsat

@[rocq_alias into_inv_local_inv]
instance into_inv_local_inv {n : level} (N : Namespace) (p : GTerm.t α n) :
    IntoInv (local_inv (hlocal := hlocal) N p) N := {}

@[rocq_alias frame_local_winv_open]
instance (priority := high) frame_local_winv_open {n : level} (m : level) (N : Namespace)
    (E Ew : CoPset) [hopen : LocalInvOpen n m N E Ew] :
    Frame false (local_winv (hlocal := hlocal) m Ew E)
      iprop(local_winv (hlocal := hlocal) m Ew E ∗
        ⌜n < m ∧ (↑N : CoPset) ⊆ E ∧ E ⊆ Ew⌝)
      iprop(emp) where
  frame := by
    iintro ⟨Hlw, -⟩
    isplitl [Hlw]
    · iexact Hlw
    ipure_intro
    exact hopen.local_inv_open

/- `iinv` first selects `ElimInv`, then specializes its input. The supplied
local world determines the levels and masks before `LocalInvOpen` is solved. -/
set_option synthInstance.checkSynthOrder false in
@[rocq_alias elim_inv_local_inv]
instance elim_inv_local_inv {n : level} (m : level) (Ew E : CoPset) (N : Namespace)
    (p : GTerm.t α n) (P Q : iProp «Σ») [hred : SLRed (β := β) n p P] :
    ElimInv True Unit (local_inv (hlocal := hlocal) N p)
      iprop(local_winv (hlocal := hlocal) m Ew E ∗
        ⌜n < m ∧ (↑N : CoPset) ⊆ E ∧ E ⊆ Ew⌝)
      (fun _ => iprop(P ∗ local_winv (hlocal := hlocal) m Ew (E \ ↑N))) true
      (some (fun _ => iprop(P -∗ local_winv (hlocal := hlocal) m Ew (E \ ↑N) -∗
        local_winv (hlocal := hlocal) m Ew E)))
      Q (fun _ => Q) where
  elim_inv := by
    intro _
    simp only [Option.getD]
    iintro ⟨#Hinv, ⟨Hlw, %Hcond⟩, Hcont⟩
    obtain ⟨Hlt, HNE, HEw⟩ := Hcond
    icases (local_inv_acc (hlocal := hlocal) m Ew E N p Hlt HNE HEw) $$ Hinv Hlw
      with ⟨HP, Hlw, Hclose⟩
    rw [hred.sl_red.to_eq]
    iapply Hcont $$ %()
    isplitl [HP Hlw]
    · isplitl [HP]
      · iexact HP
      iexact Hlw
    iexact Hclose

@[rocq_alias local_winv_init_cond]
def local_winv_init_cond : iProp «Σ» :=
  local_winv (hlocal := hlocal) 1 ⊤ ⊤

omit hlocal in
@[rocq_alias local_winv_alloc]
theorem local_winv_alloc :
    ⊢@{iProp «Σ»} o=> ∃ Hlw : localWInvGS Γ «Σ» α β τ,
      local_winv_init_cond (hlocal := Hlw) := by
  let instOwnE : inG OwnERA.{g+1} «Σ» :=
    in_subG_general Γ «Σ» (hMΓ := hinv.invGpreS_E)
  imod (own_alloc («Σ» := «Σ») (A := OwnERA.{g+1}) (iA := instOwnE)
    (a := (OwnERA.valid (⊤ : CoPset) : OwnERA.{g+1}))
    (by
      show ✓ (DisjointLeibnizSet.valid (⊤ : CoPset))
      trivial)) as (γe) HE
  imod (own_alloc («Σ» := «Σ») (A := OwnIRA α) (iA := hinv.invGpreS_I)
    (a := wsatAuthR (α := α) 0 (⊤ : CoPset))
    (wsatAuthR_valid (α := α) 0 (⊤ : CoPset))) as (γi) HI
  let Hlw : localWInvGS Γ «Σ» α β τ := ⟨γe, γi⟩
  let iG := local_winv_invGS (hlocal := Hlw)
  ihave HW : iprop(wsats (iG := iG) (β := β) 0 ⊤) $$ [HI]
  · unfold wsats wsatAuth wsatl
    simp
    isplitl [HI]
    · iexact HI
    iempintro
  imod (wsats_mon (iG := iG) (β := β) 0 1 ⊤ (Nat.zero_le _)) $$ HW with HW
  iapply own_bupd_intro
  iexists Hlw
  unfold local_winv_init_cond local_winv local_ownE local_wsats
  isplitl [HE]
  · unfold ownE
    iexact HE
  iexact HW

end

public meta section

open Lean Meta Elab Tactic

/-- The Rocq `Hint Extern` is an IPM typeclass tactic. As in Rocq,
search starts only when all three conditions have concrete inputs. -/
@[ipm_tactic_instance LocalInvOpen _ _ _ _ _]
def solveLocalInvOpen : SynthTactic := fun e => do
  -- Coq: Global Hint Extern 1 (LocalInvOpen _ _ _ _ _) => red; split; ...
  let_expr LocalInvOpen _ _ _ _ _ := e | return .continue
  if e.hasExprMVar then return .continue
  let pf ← mkFreshExprSyntheticOpaqueMVar e
  let tac ← `(tactic| (
    constructor
    refine ⟨?_, ?_, ?_⟩
    · first | assumption | (unfold level at *; omega)
    · first | solve_ndisj | set_solver
    · first | assumption | exact CoPset.subseteq_top | set_solver))
  let some [] ← observing? (withDefault <| runTacticOn pf.mvarId! tac) | return .continue
  return .success (← instantiateMVars pf)

/-- Ordinary Lean synthesis treats the semantic proposition in `SLRed` as
an input. During `iinv` it is an output. Use IPM-style instance matching
here, retaining the existing global `SLRed` instances and their priorities.
Recursion is on the reduction premises of each instance. -/
partial def resolveLocalInv (mv : Expr) (rule : Option Name := none) : MetaM Bool :=
    withIncRecDepth do
  let type ← instantiateMVars (← inferType mv)
  if rule.isNone && !type.getForallBody.isAppOf ``SLRed then
    return (← synthInstanceMainCore mv).isSome
  let insts ← SynthInstance.getInstances type
  let start ← getMCtx
  for inst in insts.reverse do
    if let some name := rule then
      unless inst.val.isConstOf name do continue
    setMCtx start
    let some (ctx, goals) ← SynthInstance.tryResolve mv inst | continue
    setMCtx ctx
    if ← goals.allM (fun g => resolveLocalInv g) then return true
  setMCtx start
  return false

@[ipm_tactic_instance ElimInv _ _ (local_inv _ _) _ _ true _ _ _]
def elimLocalInv : SynthTactic := fun e => do
  let mv ← mkFreshExprMVar e
  unless ← resolveLocalInv mv (some ``elim_inv_local_inv) do return .continue
  return .success (← instantiateMVars mv)

/-- IPM tries tactic instances before ordinary instances. Preserve Rocq's
priority by selecting the whole opening input before generic sep framing. -/
@[ipm_tactic_instance:high Frame false (local_winv _ _ _) iprop(_ ∗ _) _]
def frameLocalInv : SynthTactic := fun e => do
  let mv ← mkFreshExprMVar e
  unless ← resolveLocalInv mv (some ``frame_local_winv_open) do return .continue
  return .success (← instantiateMVars mv)

end
end CRIS
