/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Prophecy.ProphecyHeader
public import CRIS.Common.ConcRA
public import CRIS.IrisSystem.Own
public import CRIS.IrisSystem.SProp
public import CRIS.IrisSystem.BaseLogic.Bi
public import CRIS.IrisCompat.Algebra.Functions
public import CRIS.IrisCompat.Algebra.Lib.ExclAuth
public import Iris.ProofMode
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Prophecy resource algebra

Lean port of `library/prophecy/ProphecyRA.v`.
-/

namespace CRIS

open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Discrete.ExclAuth Iris.ProofMode

noncomputable section

@[rocq_alias ProphInst]
abbrev ProphInst.{g} : Type (g+1) :=
  Sigma fun P : Prophecy.t.{g} => P.Pro × List P.Obs

/-- Setoid-free counterpart of Rocq's canonical `leibnizO ProphInst`. -/
@[rocq_alias ProphInstO]
abbrev ProphInstO.{g} : Type (g+1) := ProphInst.{g}

@[rocq_alias ProphRA]
abbrev ProphRA.{g} : Type (g+2) :=
  ULift.{g+2,g+1}
    (Prophecy.ID.{g} -d> ExclAuthR (Sum Unit ProphInstO.{g}))

noncomputable instance instUCMRAProphRA : UCMRA ProphRA.{g} := inferInstance

@[rocq_alias prophGpreS]
class prophGpreS.{g} («Σ» : GRA.{g+2}) where
  proph_inG : inG ProphRA.{g} «Σ»

attribute [reducible, instance] prophGpreS.proph_inG

@[rocq_alias prophGS]
class prophGS.{g} («Σ» : GRA.{g+2}) extends prophGpreS «Σ» where
  proph_name : GName

@[reducible, rocq_alias prophΓ]
noncomputable def prophΓ.{g} : HRA.{g+2} where
  len := 1
  lookup _ := ⟨ProphRA.{g}, inferInstance⟩

@[reducible]
noncomputable def «prophΣ».{g} : GRA.{g+2} where
  len := 1
  lookup _ := ⟨ProphRA.{g}, inferInstance⟩

@[rocq_alias subG_prophG]
instance subG_prophG.{g} («Σ» : GRA.{g+2}) [subG «prophΣ».{g} «Σ»] :
    prophGpreS «Σ» where
  proph_inG := inG_ofSubGIndex («Σ₁» := «prophΣ».{g}) («Σ₂» := «Σ») 0

@[reducible]
noncomputable def subG_prophGH.{g} (Γ : HRA.{g+2}) («Σ» : GRA.{g+2}) [subHG Γ «Σ»]
    [subG (prophΓ.{g}).toGRA Γ.toGRA] : prophGpreS «Σ» where
  proph_inG :=
    let _ : inG ProphRA.{g} Γ.toGRA :=
      inG_ofSubGIndex («Σ₁» := (prophΓ.{g}).toGRA) («Σ₂» := Γ.toGRA) 0
    in_subG_general Γ «Σ»

@[reducible, rocq_alias subHG_proph]
def subHG_proph.{g} {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} [subHG Γ «Σ»]
    (_PG : prophGpreS Γ.toGRA) : prophGpreS «Σ» where
  proph_inG := in_subG_general Γ «Σ»

@[rocq_alias inGΓ_proph]
instance inGΓ_proph.{g} {Γ : HRA.{g+2}} [_PG : prophGpreS Γ.toGRA] :
    inG ProphRA.{g} Γ.toGRA :=
  _PG.proph_inG

section ProphecyRA

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [prophGS «Σ»]

@[rocq_alias dummy_proph]
def dummy_proph : Prophecy.t.{g} :=
  { Pro := ULift.{g,0} Unit
    Obs := ULift.{g,0} Unit
    consistent := fun _ _ => True
    obs_default := ULift.up ()
    coverage := fun _ => ⟨ULift.up (), fun _ => trivial⟩ }

@[rocq_alias dummy_prophinst]
def dummy_prophinst : ProphInst.{g} :=
  ⟨dummy_proph.{g}, (ULift.up (), [])⟩

@[rocq_alias proph_r]
def proph_r (id : Prophecy.ID.{g}) (v : ProphInst.{g}) : ProphRA.{g} :=
  ULift.up (discreteFunSingleton id (◯E (Sum.inr v : Sum Unit ProphInst.{g})))

@[rocq_alias cris.proph]
def proph (id : Prophecy.ID.{g}) (v : ProphInst.{g}) : iProp «Σ» :=
  let _ : inG ProphRA.{g} «Σ» := prophGS.toprophGpreS.proph_inG
  own (prophGS.proph_name «Σ») (proph_r id v)

@[rocq_alias free_id_r]
def free_id_r (P : Prophecy.ID.{g} → Prop) : ProphRA.{g} := by
  classical
  exact ULift.up (fun i =>
    if h : P i then
      ◯E (Sum.inl () : Sum Unit ProphInst.{g})
    else
      Discrete.CMRA.unit)

@[rocq_alias free_id]
def free_id (P : Prophecy.ID.{g} → Prop) : iProp «Σ» :=
  let _ : inG ProphRA.{g} «Σ» := prophGS.toprophGpreS.proph_inG
  own (prophGS.proph_name «Σ») (free_id_r P)

private theorem proph_free_id_sep (id : Prophecy.ID.{g}) (v : ProphInst.{g})
    (P : Prophecy.ID.{g} → Prop) :
    iprop(proph («Σ» := «Σ») id v ∗ free_id («Σ» := «Σ») P) ⊢ ⌜¬ P id⌝ := by
  let _ : inG ProphRA.{g} «Σ» := prophGS.toprophGpreS.proph_inG
  unfold proph free_id
  refine BIBase.Entails.trans
    (own_valid_2 («Σ» := «Σ») (prophGS.proph_name «Σ») (proph_r id v)
      (free_id_r P)) ?_
  apply pure_mono
  intro hvalid hP
  have hvalid_id := hvalid id
  change ✓ ((proph_r id v).down id • (free_id_r P).down id) at hvalid_id
  unfold proph_r free_id_r at hvalid_id
  dsimp at hvalid_id
  rw [discreteFunLookupSingleton] at hvalid_id
  simp [hP] at hvalid_id
  exact (Iris.Discrete.ExclAuth.frag_op_valid (Sum.inr v : Sum Unit ProphInst.{g}) (Sum.inl ())).mp
    hvalid_id

@[rocq_alias proph_free_id]
theorem proph_free_id (id : Prophecy.ID.{g}) (v : ProphInst.{g})
    (P : Prophecy.ID.{g} → Prop) :
    ⊢@{iProp «Σ»} iprop(proph («Σ» := «Σ») id v -∗ free_id («Σ» := «Σ») P -∗
      ⌜¬ P id⌝) := by
  iintro A B
  iapply (proph_free_id_sep («Σ» := «Σ») id v P)
  isplitl [A]
  · iexact A
  · iexact B

@[rocq_alias free_id_r_split]
theorem free_id_r_split (P Q R : Prophecy.ID.{g} → Prop)
    (IFF : ∀ i, P i ↔ Q i ∨ R i)
    (DISJ : ¬ ∃ i, Q i ∧ R i) :
    free_id_r P = free_id_r Q • free_id_r R := by
  apply ULift.ext
  funext i
  change (free_id_r P).down i =
    (free_id_r Q).down i • (free_id_r R).down i
  unfold free_id_r
  by_cases hP : P i
  · have hqr : Q i ∨ R i := (IFF i).mp hP
    cases hqr with
    | inl hQ =>
        have hR : ¬ R i := fun hR => DISJ ⟨i, hQ, hR⟩
        simp [hP, hQ, hR, Discrete.CMRA.unit_right_id]
    | inr hR =>
        have hQ : ¬ Q i := fun hQ => DISJ ⟨i, hQ, hR⟩
        simp [hP, hQ, hR, Iris.ORA.unit_left_id]
  · have hQ : ¬ Q i := fun hQ => hP ((IFF i).mpr (Or.inl hQ))
    have hR : ¬ R i := fun hR => hP ((IFF i).mpr (Or.inr hR))
    simp [hP, hQ, hR, Iris.ORA.unit_left_id]

@[rocq_alias free_id_split_singleton]
theorem free_id_split_singleton (P : Prophecy.ID.{g} → Prop) (i : Prophecy.ID.{g}) :
    P i →
    free_id («Σ» := «Σ») P ⊢ iprop(free_id («Σ» := «Σ») (fun x => x = i) ∗
      free_id («Σ» := «Σ») (fun x => if x = i then False else P x)) := by
  intro Pi
  have hsplit : free_id_r P =
      free_id_r (fun x : Prophecy.ID.{g} => x = i) •
        free_id_r (fun x : Prophecy.ID.{g} => if x = i then False else P x) := by
    apply free_id_r_split
    · intro x
      constructor
      · intro hP
        by_cases hx : x = i
        · exact Or.inl hx
        · exact Or.inr (by simp [hx, hP])
      · intro h
        rcases h with hx | hrest
        · subst hx
          exact Pi
        · by_cases hx : x = i
          · simp [hx] at hrest
          · simpa [hx] using hrest
    · intro h
      rcases h with ⟨x, hx, hrest⟩
      subst hx
      simp at hrest
  unfold free_id
  rw [← own_op]
  rw [← hsplit]

@[rocq_alias free_id_split]
theorem free_id_split (P Q : Prophecy.ID.{g} → Prop) [∀ x, Decidable (Q x)] :
    free_id («Σ» := «Σ») P ⊢ iprop(free_id («Σ» := «Σ») (fun x => P x ∧ Q x) ∗
      free_id («Σ» := «Σ») (fun x => P x ∧ ¬ Q x)) := by
  have hsplit : free_id_r P =
      free_id_r (fun x : Prophecy.ID.{g} => P x ∧ Q x) •
        free_id_r (fun x : Prophecy.ID.{g} => P x ∧ ¬ Q x) := by
    apply free_id_r_split
    · intro x
      constructor
      · intro hP
        by_cases hQ : Q x
        · exact Or.inl ⟨hP, hQ⟩
        · exact Or.inr ⟨hP, hQ⟩
      · intro h
        rcases h with h | h
        · exact h.1
        · exact h.1
    · intro h
      rcases h with ⟨x, ⟨_, hQ⟩, ⟨_, hnQ⟩⟩
      exact hnQ hQ
  unfold free_id
  rw [← own_op]
  rw [← hsplit]

@[rocq_alias free_id_iff]
theorem free_id_iff (P Q : Prophecy.ID.{g} → Prop) :
    (∀ i, P i ↔ Q i) →
    free_id («Σ» := «Σ») P ⊣⊢ free_id («Σ» := «Σ») Q := by
  intro Hi
  have h : free_id_r P = free_id_r Q := by
    apply ULift.ext
    funext i
    change (free_id_r P).down i = (free_id_r Q).down i
    unfold free_id_r
    by_cases hP : P i
    · have hQ : Q i := (Hi i).mp hP
      simp [hP, hQ, Iris.ORA.unit_left_id, Discrete.CMRA.unit_right_id]
    · have hQ : ¬ Q i := fun hQ => hP ((Hi i).mpr hQ)
      simp [hP, hQ, Iris.ORA.unit_left_id, Discrete.CMRA.unit_right_id]
  unfold free_id
  rw [h]
  exact .rfl

@[rocq_alias free_id_incl]
theorem free_id_incl (P Q : Prophecy.ID.{g} → Prop) (INCL : ∀ i, Q i → P i) :
    free_id («Σ» := «Σ») P ⊢ free_id («Σ» := «Σ») Q := by
  unfold free_id
  apply own_mono
  refine ⟨free_id_r (fun i : Prophecy.ID.{g} => P i ∧ ¬ Q i), ?_⟩
  apply ULift.ext
  funext i
  change (free_id_r P).down i =
    (free_id_r Q).down i • (free_id_r (fun i => P i ∧ ¬ Q i)).down i
  unfold free_id_r
  by_cases hQ : Q i
  · have hP : P i := INCL i hQ
    simp [hP, hQ, Discrete.CMRA.unit_right_id]
  · by_cases hP : P i
    · simp [hP, hQ, Iris.ORA.unit_left_id]
    · simp [hP, hQ, Iris.ORA.unit_left_id]

@[rocq_alias free_id_sep_or]
theorem free_id_sep_or (P Q : Prophecy.ID.{g} → Prop) :
    iprop(free_id («Σ» := «Σ») P ∗ free_id («Σ» := «Σ») Q) ⊢
      free_id («Σ» := «Σ») (fun i => P i ∨ Q i) := by
  unfold free_id
  rw [← own_op]
  apply own_mono
  refine ⟨free_id_r (fun i : Prophecy.ID.{g} => P i ∧ Q i), ?_⟩
  apply ULift.ext
  funext i
  change (free_id_r P).down i • (free_id_r Q).down i =
    (free_id_r (fun i => P i ∨ Q i)).down i •
      (free_id_r (fun i => P i ∧ Q i)).down i
  unfold free_id_r
  by_cases hP : P i <;> by_cases hQ : Q i <;> simp [hP, hQ, Iris.ORA.unit_left_id, Discrete.CMRA.unit_right_id]

@[rocq_alias free_id_sep_or_iff]
theorem free_id_sep_or_iff (P Q : Prophecy.ID.{g} → Prop)
    (EXCL : ∀ x, P x → Q x → False) :
    iprop(free_id («Σ» := «Σ») P ∗ free_id («Σ» := «Σ») Q) ⊣⊢
      free_id («Σ» := «Σ») (fun i => P i ∨ Q i) := by
  have hsplit : free_id_r (fun i : Prophecy.ID.{g} => P i ∨ Q i) =
      free_id_r P • free_id_r Q := by
    apply free_id_r_split
    · intro i
      exact Iff.rfl
    · intro h
      rcases h with ⟨i, hP, hQ⟩
      exact EXCL i hP hQ
  unfold free_id
  rw [← own_op]
  rw [← hsplit]
  exact .rfl

@[rocq_alias free_id_sepL]
theorem free_id_sepL {A : Type _} (l : List A) (ND : l.Nodup)
    (P : A → Prophecy.ID.{g} → Prop)
    (EXCL : ∀ a b, a ≠ b → ∀ x, P a x → P b x → False) :
    (iprop([∗list] x ∈ l, free_id («Σ» := «Σ») (P x)) : iProp «Σ») ⊣⊢
      match l with
      | [] => emp
      | _ => free_id («Σ» := «Σ») (fun i => ∃ x, x ∈ l ∧ P x i) := by
  induction l with
  | nil =>
      exact Iris.BI.BigSepL.bigSepL_nil
  | cons a l ih =>
      have Hnotin : a ∉ l := (List.nodup_cons.mp ND).1
      have NDtail : l.Nodup := (List.nodup_cons.mp ND).2
      cases l with
      | nil =>
          refine (Iris.BI.BigSepL.bigSepL_singleton (Φ := fun _ x =>
            free_id («Σ» := «Σ») (P x))).trans ?_
          exact free_id_iff («Σ» := «Σ») (P a)
            (fun i => ∃ x, x ∈ [a] ∧ P x i) (by
              intro i
              constructor
              · intro hPi
                exact ⟨a, by simp, hPi⟩
              · rintro ⟨x, hxmem, hxP⟩
                have hx : x = a := by simpa using hxmem
                simpa [hx] using hxP)
      | cons b tl =>
          have ihTail :
              (iprop([∗list] x ∈ b :: tl, free_id («Σ» := «Σ») (P x)) :
                iProp «Σ») ⊣⊢
                free_id («Σ» := «Σ») (fun i => ∃ x, x ∈ b :: tl ∧ P x i) := by
            simpa using ih NDtail
          refine (Iris.BI.BigSepL.bigSepL_cons (Φ := fun _ x =>
            free_id («Σ» := «Σ») (P x))).trans ?_
          refine (Iris.BI.sep_congr_right ihTail).trans ?_
          refine (free_id_sep_or_iff («Σ» := «Σ») (P a)
            (fun i => ∃ x, x ∈ b :: tl ∧ P x i) ?_).trans ?_
          · intro i hPa hTail
            rcases hTail with ⟨x, hxmem, hxP⟩
            by_cases hax : a = x
            · subst hax
              exact Hnotin hxmem
            · exact EXCL a x hax i hPa hxP
          · exact free_id_iff («Σ» := «Σ»)
              (fun i => P a i ∨ ∃ x, x ∈ b :: tl ∧ P x i)
              (fun i => ∃ x, x ∈ a :: b :: tl ∧ P x i) (by
                intro i
                constructor
                · intro h
                  rcases h with hPa | ⟨x, hxmem, hxP⟩
                  · exact ⟨a, by simp, hPa⟩
                  · exact ⟨x, by simp [hxmem], hxP⟩
                · rintro ⟨x, hxmem, hxP⟩
                  have hx : x = a ∨ x ∈ b :: tl := by simpa using hxmem
                  rcases hx with rfl | hxmem
                  · exact Or.inl hxP
                  · exact Or.inr ⟨x, hxmem, hxP⟩)

@[rocq_alias proph_auth_r]
def proph_auth_r (P : Prophecy.ID.{g} → Prop) (map : Prophecy.ID.{g} → ProphInst.{g}) :
    ProphRA.{g} := by
  classical
  exact ULift.up (fun id =>
    if h : P id then
      ●E (Sum.inl () : Sum Unit ProphInst.{g})
    else
      ●E (Sum.inr (map id) : Sum Unit ProphInst.{g}))

@[rocq_alias proph_auth]
def proph_auth (P : Prophecy.ID.{g} → Prop) (map : Prophecy.ID.{g} → ProphInst.{g}) :
    iProp «Σ» :=
  let _ : inG ProphRA.{g} «Σ» := prophGS.toprophGpreS.proph_inG
  own (prophGS.proph_name «Σ») (proph_auth_r P map)

theorem proph_new_update (P : Prophecy.ID.{g} → Prop)
    (map map' : Prophecy.ID.{g} → ProphInst.{g})
    (id : Prophecy.ID.{g}) (v : ProphInst.{g})
    (Hfree : P id)
    (Hmap : map' id = v)
    (Hmap_ne : ∀ id', id' ≠ id → map' id' = map id') :
    free_id_r (fun id' : Prophecy.ID.{g} => id' = id) • proph_auth_r P map ~~>₀
      proph_r id v •
        proph_auth_r (fun id' : Prophecy.ID.{g} => P id' ∧ id' ≠ id) map' := by
  apply ulift_update
  apply discreteFunUpdate
  intro id'
  rw [discreteFunLookupOp, discreteFunLookupOp]
  unfold free_id_r proph_auth_r proph_r
  dsimp
  by_cases heq : id' = id
  · subst id'
    simp [Hfree, Hmap]
    rw [Discrete.CMRA.comm]
    refine Update.trans (Iris.Discrete.ExclAuth.update (Sum.inl () : Sum Unit ProphInst.{g})
      (Sum.inl () : Sum Unit ProphInst.{g}) (Sum.inr v)) ?_
    rw [Discrete.CMRA.comm]
    exact Update.id
  · have hnot : ¬ id' = id := heq
    have hne : id ≠ id' := fun h => heq h.symm
    rw [discreteFunLookupSingleton_ne (h := hne)]
    by_cases hP : P id'
    · simp [hnot, hP]
      exact Update.id
    · simp [hnot, hP, Hmap_ne id' heq]
      exact Update.id

theorem proph_resolve_update (P : Prophecy.ID.{g} → Prop)
    (map map' : Prophecy.ID.{g} → ProphInst.{g})
    (id : Prophecy.ID.{g}) (v v' : ProphInst.{g})
    (Hnotfree : ¬ P id)
    (Hmap : map id = v)
    (Hmap' : map' id = v')
    (Hmap_ne : ∀ id', id' ≠ id → map' id' = map id') :
    proph_r id v • proph_auth_r P map ~~>₀
      proph_r id v' • proph_auth_r P map' := by
  apply ulift_update
  apply discreteFunUpdate
  intro id'
  rw [discreteFunLookupOp, discreteFunLookupOp]
  unfold proph_r proph_auth_r
  dsimp
  by_cases heq : id' = id
  · subst id'
    simp [Hnotfree, Hmap, Hmap']
    rw [Discrete.CMRA.comm]
    refine Update.trans (Iris.Discrete.ExclAuth.update (Sum.inr v : Sum Unit ProphInst.{g})
      (Sum.inr v : Sum Unit ProphInst.{g}) (Sum.inr v')) ?_
    rw [Discrete.CMRA.comm]
    exact Update.id
  · by_cases hP : P id'
    · have hne : id ≠ id' := fun h => heq h.symm
      rw [discreteFunLookupSingleton_ne (h := hne),
        discreteFunLookupSingleton_ne (x := id) (x' := id') (h := hne)]
      simp [hP]
      exact Update.id
    · have hne : id ≠ id' := fun h => heq h.symm
      rw [discreteFunLookupSingleton_ne (h := hne),
        discreteFunLookupSingleton_ne (x := id) (x' := id') (h := hne)]
      simp [hP, Hmap_ne id' heq]
      exact Update.id

theorem proph_close_update (P : Prophecy.ID.{g} → Prop)
    (map : Prophecy.ID.{g} → ProphInst.{g})
    (id : Prophecy.ID.{g}) (v : ProphInst.{g})
    (Hnotfree : ¬ P id)
    (Hmap : map id = v) :
    proph_r id v • proph_auth_r P map ~~>₀
      free_id_r (fun id' : Prophecy.ID.{g} => id' = id) •
        proph_auth_r (fun id' : Prophecy.ID.{g} => P id' ∨ id' = id) map := by
  apply ulift_update
  apply discreteFunUpdate
  intro id'
  rw [discreteFunLookupOp, discreteFunLookupOp]
  unfold proph_r proph_auth_r free_id_r
  dsimp
  by_cases heq : id' = id
  · subst id'
    simp [Hnotfree, Hmap]
    rw [Discrete.CMRA.comm]
    refine Update.trans (Iris.Discrete.ExclAuth.update (Sum.inr v : Sum Unit ProphInst.{g})
      (Sum.inr v : Sum Unit ProphInst.{g}) (Sum.inl ())) ?_
    rw [Discrete.CMRA.comm]
    exact Update.id
  · by_cases hP : P id'
    · have hne : id ≠ id' := fun h => heq h.symm
      rw [discreteFunLookupSingleton_ne (h := hne)]
      simp [heq, hP]
      exact Update.id
    · have hne : id ≠ id' := fun h => heq h.symm
      rw [discreteFunLookupSingleton_ne (h := hne)]
      simp [heq, hP]
      exact Update.id

theorem free_id_auth_valid (P : Prophecy.ID.{g} → Prop)
    (map : Prophecy.ID.{g} → ProphInst.{g}) (id : Prophecy.ID.{g}) :
    ✓ (free_id_r (fun id' : Prophecy.ID.{g} => id' = id) • proph_auth_r P map) →
      P id := by
  intro Hvalid
  have Hvalid_id := Hvalid id
  change ✓ ((free_id_r (fun id' => id' = id)).down id •
    (proph_auth_r P map).down id) at Hvalid_id
  unfold free_id_r proph_auth_r at Hvalid_id
  by_cases hP : P id
  · exact hP
  · simp [hP] at Hvalid_id
    have Hagree : (Sum.inr (map id) : Sum Unit ProphInst.{g}) = Sum.inl () :=
      Iris.Discrete.ExclAuth.agree (by simpa [Discrete.CMRA.comm] using Hvalid_id)
    cases Hagree

theorem proph_auth_valid (P : Prophecy.ID.{g} → Prop)
    (map : Prophecy.ID.{g} → ProphInst.{g}) (id : Prophecy.ID.{g})
    (v : ProphInst.{g}) :
    ✓ (proph_r id v • proph_auth_r P map) →
      ¬ P id ∧ map id = v := by
  intro Hvalid
  have Hvalid_id := Hvalid id
  change ✓ ((proph_r id v).down id • (proph_auth_r P map).down id) at Hvalid_id
  unfold proph_r proph_auth_r at Hvalid_id
  dsimp at Hvalid_id
  rw [discreteFunLookupSingleton] at Hvalid_id
  by_cases hP : P id
  · simp [hP] at Hvalid_id
    have Hagree : (Sum.inl () : Sum Unit ProphInst.{g}) = Sum.inr v :=
      Iris.Discrete.ExclAuth.agree (by simpa [Discrete.CMRA.comm] using Hvalid_id)
    cases Hagree
  · simp [hP] at Hvalid_id
    have Hagree : (Sum.inr (map id) : Sum Unit ProphInst.{g}) = Sum.inr v :=
      Iris.Discrete.ExclAuth.agree (by simpa [Discrete.CMRA.comm] using Hvalid_id)
    injection Hagree with Hmap
    exact ⟨hP, Hmap⟩

end ProphecyRA

section ProphecyAlloc

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [PGpre : prophGpreS «Σ»]

@[rocq_alias proph_alloc]
theorem proph_alloc :
    ⊢@{iProp «Σ»} o=> ∃ (_PG : prophGS «Σ»),
      iprop(proph_auth («Σ» := «Σ») (fun _ : Prophecy.ID.{g} => True)
          (fun _ => dummy_prophinst.{g}) ∗
        free_id («Σ» := «Σ») (fun _ : Prophecy.ID.{g} => True)) := by
  let inst : inG ProphRA.{g} «Σ» := PGpre.proph_inG
  let Pfull : Prophecy.ID.{g} → Prop := fun _ => True
  let map : Prophecy.ID.{g} → ProphInst.{g} := fun _ => dummy_prophinst.{g}
  have hvalid : ✓ (proph_auth_r Pfull map • free_id_r Pfull) := by
    intro i
    change ✓ ((proph_auth_r Pfull map).down i • (free_id_r Pfull).down i)
    unfold proph_auth_r free_id_r Pfull
    simp
    exact Iris.Discrete.ExclAuth.valid (Sum.inl () : Sum Unit ProphInst.{g})
  imod (own_alloc («Σ» := «Σ») (A := ProphRA.{g}) (iA := inst)
    (a := proph_auth_r Pfull map • free_id_r Pfull) hvalid) as (γp) H
  let hProph : prophGS «Σ» := { toprophGpreS := PGpre, proph_name := γp }
  iapply own_bupd_intro
  iexists hProph
  ihave H := (BIBase.Entails.of_eq (own_op γp
    (proph_auth_r Pfull map) (free_id_r Pfull))) $$ H
  icases H with ⟨HA, HF⟩
  isplitl [HA]
  · unfold proph_auth
    iexact HA
  · unfold free_id
    iexact HF

end ProphecyAlloc

section SynProph

variable {α : GAT.t.{g+2}} {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}}
variable [subHG Γ «Σ»] [SPropiProp.synG Γ α]
variable {β : GATIntp.t (iProp «Σ») α}
variable [SPropiProp.semG Γ α «Σ» β]
variable [PG : prophGS Γ.toGRA]

@[rocq_alias syn_proph]
def syn_proph {n : level} (id : Prophecy.ID.{g}) (v : ProphInst.{g}) : GTerm.t α n :=
  SPropiProp.syn_own (Γ := Γ) (α := α) (n := n)
    (M := ProphRA.{g}) (INM := inGΓ_proph (Γ := Γ)) (prophGS.proph_name Γ.toGRA)
    (proph_r id v)

@[rocq_alias proph_red]
instance proph_red (n : level) (id : Prophecy.ID.{g}) (v : ProphInst.{g}) :
    SLRed n (syn_proph (Γ := Γ) (α := α) (n := n) id v)
      (let _ : prophGS «Σ» :=
       { toprophGpreS := subHG_proph PG.toprophGpreS
         proph_name := prophGS.proph_name Γ.toGRA }
       proph («Σ» := «Σ») id v) where
  sl_red := by
    show (GTermSem.t (β := β) n (syn_proph (Γ := Γ) (α := α) id v) : iProp «Σ») ⊣⊢ _
    have h := (SPropiProp.own_red (Γ := Γ) (α := α) (β := β)
      (M := ProphRA.{g}) (INM := inGΓ_proph (Γ := Γ)) n
      (prophGS.proph_name Γ.toGRA) (proph_r id v)).sl_red
    unfold proph syn_proph
    exact h

end SynProph

end

end CRIS
