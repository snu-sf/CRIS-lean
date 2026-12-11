/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingAux
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # View-preserving helping simulation rules

Lean port of `library/helping/HelpingOnOffAux.v`.
-/

namespace CRIS

open itreeS
open Paco
open Iris Iris.Discrete BI Iris.Discrete.CMRA Iris.Std Iris.ProofMode
open scoped itreeS.ITreeNotations
open scoped CRIS

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace HelpingOnOffAux

variable {Γ : HRA.{g+2}} {«Σ» : GRA.{g+2}} {α : GAT.t.{g+2}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{g+2}}
variable [hsub : subHG Γ «Σ»] [hinv : invGS Γ «Σ» α]
variable [hcris : crisG Γ «Σ» α β τ]
variable [hsch : schGS Γ «Σ» α]

include hsub hinv hcris hsch

omit hsub hinv hcris hsch in
private theorem list_set_id {A : Type u} (xs : List A) {i : Nat} {x : A}
    (h : xs[i]? = some x) : xs.set i x = xs := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_set]
  by_cases hij : i = j
  · subst j
    rcases List.getElem?_eq_some_iff.mp h with ⟨hlt, hval⟩
    simp [hlt, hval]
  · simp [hij]

omit hsub hinv hcris hsch in
private theorem smj_le_top (p : smj) : smj_le p smj_top := by
  cases p <;> simp [smj_le, smj_ltb]

@[rocq_alias gsim_Guarantee_both_view]
theorem gsim_Guarantee_both_view (Priv P : iProp «Σ»)
    {r g : GSimRel.{g+1,g+2,g+2}}
    (RR : threadRet.{g+1} «Σ» → threadRet.{g+1} «Σ» → Prop)
    (p_s p_t : smj) (st_s st_t : GMap key (Option Any.t.{g+1}))
    (prog_s prog_t : lmodProg.{g+1} «Σ»)
    (tid_s tid_t : Nat) (tp_s tp_t : List (lmodThread.{g+1} «Σ»))
    (k_s k_t : Unit → Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
    (res_t res_s : GRAUR «Σ») :
    tp_s[tid_s]? = some (⇓cris (crisGuarantee P k_s)) →
    tp_t[tid_t]? = some (⇓cris (crisGuarantee P k_t)) →
    ✓ res_s →
    ((Own res_s : iProp «Σ») ⊢ iprop(|==> (Own res_t ∗ Priv))) →
    (∀ (res_t1 res_s1 : GRAUR «Σ»), ✓ res_s1 →
      ((Own res_s1 : iProp «Σ») ⊢ iprop(|==> (Own res_t1 ∗ Priv))) →
      gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) r g
        (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR smj_top smj_top
        (interpThread prog_s tid_s (tp_s.set tid_s (⇓cris (k_s ())))
          (st_s, res_s1))
        (interpThread prog_t tid_t (tp_t.set tid_t (⇓cris (k_t ())))
          (st_t, res_t1))) →
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) r g
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR p_s p_t
      (interpThread prog_s tid_s tp_s (st_s, res_s))
      (interpThread prog_t tid_t tp_t (st_t, res_t)) := by
  intro Hin_s Hin_t Hres Hview Hk
  refine gsim_Guarantee_tgt (Hi := Hin_t) ?_
  intro res_t1 Hres_t1
  have Hsrc :
      (Own res_s : iProp «Σ») ⊢ iprop(|==> (P ∗ (Own res_t1 ∗ Priv))) := by
    iintro Hrs
    imod Hview $$ Hrs with ⟨Hrt, Hpriv⟩
    imod Hres_t1.2 $$ Hrt with ⟨HP, Hrt⟩
    imodintro
    isplitl [HP]
    · iexact HP
    · isplitl [Hrt]
      · iexact Hrt
      · iexact Hpriv
  rcases Own_bupd_split Hsrc Hres with
    ⟨res_p, res_s1, Hsplit, Hres_p, Hview1, Hsplit_valid⟩
  have Hres_s1 : ✓ res_s1 := Discrete.CMRA.valid_op_right Hsplit_valid
  refine gsim_Guarantee_src (Hi := Hin_s) ?_
  refine ⟨res_s1, Hres_s1, ?_, ?_⟩
  · iintro Hrs
    imod Hsplit $$ Hrs with ⟨Hp, Hrs1⟩
    imodintro
    isplitl [Hp]
    · iapply Hres_p
      iexact Hp
    · iexact Hrs1
  · refine Hk res_t1 res_s1 Hres_s1 ?_
    iintro Hrs1
    imodintro
    iapply Hview1
    iexact Hrs1

@[rocq_alias gsim_Assume_both_view]
theorem gsim_Assume_both_view (Priv P : iProp «Σ»)
    {r g : GSimRel.{g+1,g+2,g+2}}
    (RR : threadRet.{g+1} «Σ» → threadRet.{g+1} «Σ» → Prop)
    (p_s p_t : smj) (st_s st_t : GMap key (Option Any.t.{g+1}))
    (prog_s prog_t : lmodProg.{g+1} «Σ»)
    (tid_s tid_t : Nat) (tp_s tp_t : List (lmodThread.{g+1} «Σ»))
    (k_s k_t : Unit → Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
    (res_t res_s : GRAUR «Σ») :
    tp_s[tid_s]? = some (⇓cris (crisAssume P k_s)) →
    tp_t[tid_t]? = some (⇓cris (crisAssume P k_t)) →
    ✓ res_s →
    ((Own res_s : iProp «Σ») ⊢ iprop(|==> (Own res_t ∗ Priv))) →
    (∀ (res_t1 res_s1 : GRAUR «Σ»), ✓ res_s1 →
      ((Own res_s1 : iProp «Σ») ⊢ iprop(|==> (Own res_t1 ∗ Priv))) →
      gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) r g
        (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR smj_top smj_top
        (interpThread prog_s tid_s (tp_s.set tid_s (⇓cris (k_s ())))
          (st_s, res_s1))
        (interpThread prog_t tid_t (tp_t.set tid_t (⇓cris (k_t ())))
          (st_t, res_t1))) →
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) r g
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR p_s p_t
      (interpThread prog_s tid_s tp_s (st_s, res_s))
      (interpThread prog_t tid_t tp_t (st_t, res_t)) := by
  intro Hin_s Hin_t Hres Hview Hk
  refine gsim_Assume_src (Hi := Hin_s) ?_
  intro res_s1 Hres_s1
  rcases Own_bupd_split Hres_s1.2 Hres_s1.1 with
    ⟨res_p, res_f, Hsplit, Hres_p, Hres_f, Hsplit_valid⟩
  have Hres_t1 : ✓ (res_t • res_p) := by
    apply Own_wand_valid (a1 := res_s1)
    · iintro Hrs1
      imod Hsplit $$ Hrs1 with ⟨Hp, Hf⟩
      ihave Hrs := Hres_f $$ Hf
      imod Hview $$ Hrs with ⟨Ht, Hpriv⟩
      imodintro
      rw [Own_op]
      isplitl [Ht]
      · iexact Ht
      · iexact Hp
    · exact Hres_s1.1
  refine gsim_Assume_tgt (Hi := Hin_t) ?_
  refine ⟨res_t • res_p, Hres_t1, ?_, ?_⟩
  · rw [Own_op]
    iintro ⟨Ht, Hp⟩
    imodintro
    isplitl [Hp]
    · iapply Hres_p
      iexact Hp
    · iexact Ht
  · refine Hk (res_t • res_p) res_s1 Hres_s1.1 ?_
    iintro Hrs1
    imod Hsplit $$ Hrs1 with ⟨Hp, Hf⟩
    ihave Hrs := Hres_f $$ Hf
    imod Hview $$ Hrs with ⟨Ht, Hpriv⟩
    imodintro
    rw [Own_op]
    isplitl [Ht Hp]
    · isplitl [Ht]
      · iexact Ht
      · iexact Hp
    · iexact Hpriv

@[rocq_alias gsim_AssumeRes_both_view]
theorem gsim_AssumeRes_both_view (Priv : iProp «Σ») (x : GRAUR «Σ»)
    {r g : GSimRel.{g+1,g+2,g+2}}
    (RR : threadRet.{g+1} «Σ» → threadRet.{g+1} «Σ» → Prop)
    (p_s p_t : smj) (st_s st_t : GMap key (Option Any.t.{g+1}))
    (prog_s prog_t : lmodProg.{g+1} «Σ»)
    (tid_s tid_t : Nat) (tp_s tp_t : List (lmodThread.{g+1} «Σ»))
    (k_s k_t : Unit → Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
    (res_t res_s : GRAUR «Σ») :
    tp_s[tid_s]? = some (⇓cris (crisAssumeRes x k_s)) →
    tp_t[tid_t]? = some (⇓cris (crisAssumeRes x k_t)) →
    ✓ res_s →
    ((Own res_s : iProp «Σ») ⊢ iprop(|==> (Own res_t ∗ Priv))) →
    (✓ (x • res_s) →
      ((Own (x • res_s) : iProp «Σ») ⊢
        iprop(|==> (Own (x • res_t) ∗ Priv))) →
      gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) r g
        (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR smj_top smj_top
        (interpThread prog_s tid_s (tp_s.set tid_s (⇓cris (k_s ())))
          (st_s, x • res_s))
        (interpThread prog_t tid_t (tp_t.set tid_t (⇓cris (k_t ())))
          (st_t, x • res_t))) →
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) r g
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR p_s p_t
      (interpThread prog_s tid_s tp_s (st_s, res_s))
      (interpThread prog_t tid_t tp_t (st_t, res_t)) := by
  intro Hin_s Hin_t Hres Hview Hk
  refine gsim_AssumeRes_src (Hi := Hin_s) ?_
  intro Hres1
  have Hview1 :
      (Own (x • res_s) : iProp «Σ») ⊢
        iprop(|==> (Own (x • res_t) ∗ Priv)) := by
    rw [Own_op, Own_op]
    iintro ⟨Hx, Hrs⟩
    imod Hview $$ Hrs with ⟨Hrt, Hpriv⟩
    imodintro
    isplitl [Hx Hrt]
    · isplitl [Hx]
      · iexact Hx
      · iexact Hrt
    · iexact Hpriv
  have Hres_t1 : ✓ (x • res_t) :=
    Own_wand_valid (a1 := x • res_s) (a2 := x • res_t) (by
      iintro Hrs
      imod Hview1 $$ Hrs with ⟨Hrt, Hpriv⟩
      imodintro
      iexact Hrt) Hres1
  refine gsim_AssumeRes_tgt (Hi := Hin_t) ?_
  refine ⟨Hres_t1, ?_⟩
  exact Hk Hres1 Hview1

@[rocq_alias gsim_option_Guarantee_both_view]
theorem gsim_option_Guarantee_both_view (Priv : iProp «Σ»)
    (N : Option Namespace)
    {r g : GSimRel.{g+1,g+2,g+2}}
    (RR : threadRet.{g+1} «Σ» → threadRet.{g+1} «Σ» → Prop)
    (p_s p_t : smj) (st_s st_t : GMap key (Option Any.t.{g+1}))
    (prog_s prog_t : lmodProg.{g+1} «Σ»)
    (tid_s tid_t : Nat) (tp_s tp_t : List (lmodThread.{g+1} «Σ»))
    (scp : List String)
    (k_s k_t : Unit → Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
    (res_t res_s : GRAUR «Σ») :
    tp_s[tid_s]? =
      some (⇓cris (x <- SB.sandbox (msk_scp scp msk_true)
        (option_Guarantee (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N) ;;
        k_s x)) →
    tp_t[tid_t]? =
      some (⇓cris (x <- SB.sandbox (msk_scp scp msk_true)
        (option_Guarantee (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N) ;;
        k_t x)) →
    ✓ res_s →
    ((Own res_s : iProp «Σ») ⊢ iprop(|==> (Own res_t ∗ Priv))) →
    (∀ (res_t1 res_s1 : GRAUR «Σ»), ✓ res_s1 →
      ((Own res_s1 : iProp «Σ») ⊢ iprop(|==> (Own res_t1 ∗ Priv))) →
      gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) r g
        (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR p_s p_t
        (interpThread prog_s tid_s (tp_s.set tid_s (⇓cris (k_s ())))
          (st_s, res_s1))
        (interpThread prog_t tid_t (tp_t.set tid_t (⇓cris (k_t ())))
          (st_t, res_t1))) →
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) r g
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR p_s p_t
      (interpThread prog_s tid_s tp_s (st_s, res_s))
      (interpThread prog_t tid_t tp_t (st_t, res_t)) := by
  intro Hin_s Hin_t Hres Hview Hk
  cases N with
  | none =>
      have Hs : tp_s[tid_s]? = some (⇓cris (k_s ())) := by
        simpa [option_Guarantee, SBRed.ret, itreeS.bind_ret_l] using Hin_s
      have Ht : tp_t[tid_t]? = some (⇓cris (k_t ())) := by
        simpa [option_Guarantee, SBRed.ret, itreeS.bind_ret_l] using Hin_t
      have Hsset : tp_s.set tid_s (⇓cris (k_s ())) = tp_s := list_set_id tp_s Hs
      have Htset : tp_t.set tid_t (⇓cris (k_t ())) = tp_t := list_set_id tp_t Ht
      have Hsim := Hk res_t res_s Hres Hview
      rw [Hsset, Htset] at Hsim
      exact Hsim
  | some N =>
      let P : iProp «Σ» := winv (α := α) (β := β) ((↑N : CoPset), (↑N : CoPset))
      have Hs : tp_s[tid_s]? = some (⇓cris (crisGuarantee P k_s)) := by
        simpa [P, option_Guarantee, SBRed.bind, SBRed.ret, SBRed.vis,
          itreeS.trigger, ITree.trigger, crisGuarantee, subevent_ag_cris_eq,
          msk_scp, msk_true, SB.msk_default, itreeS.bind_bind,
          itreeS.bind_ret_l] using Hin_s
      have Ht : tp_t[tid_t]? = some (⇓cris (crisGuarantee P k_t)) := by
        simpa [P, option_Guarantee, SBRed.bind, SBRed.ret, SBRed.vis,
          itreeS.trigger, ITree.trigger, crisGuarantee, subevent_ag_cris_eq,
          msk_scp, msk_true, SB.msk_default, itreeS.bind_bind,
          itreeS.bind_ret_l] using Hin_t
      refine gsim_Guarantee_both_view (Γ := Γ) (α := α) (β := β) (τ := τ)
        Priv P RR p_s p_t st_s st_t
        prog_s prog_t tid_s tid_t tp_s tp_t k_s k_t res_t res_s
        Hs Ht Hres Hview ?_
      intro res_t1 res_s1 Hres_s1 Hview1
      exact GSimAux.gsim_flag (smj_le_top p_s) (smj_le_top p_t)
        (Hk res_t1 res_s1 Hres_s1 Hview1)

@[rocq_alias gsim_option_Assume_both_view]
theorem gsim_option_Assume_both_view (Priv : iProp «Σ»)
    (N : Option Namespace)
    {r g : GSimRel.{g+1,g+2,g+2}}
    (RR : threadRet.{g+1} «Σ» → threadRet.{g+1} «Σ» → Prop)
    (p_s p_t : smj) (st_s st_t : GMap key (Option Any.t.{g+1}))
    (prog_s prog_t : lmodProg.{g+1} «Σ»)
    (tid_s tid_t : Nat) (tp_s tp_t : List (lmodThread.{g+1} «Σ»))
    (scp : List String)
    (k_s k_t : Unit → Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1})
    (res_t res_s : GRAUR «Σ») :
    tp_s[tid_s]? =
      some (⇓cris (x <- SB.sandbox (msk_scp scp msk_true)
        (option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N) ;;
        k_s x)) →
    tp_t[tid_t]? =
      some (⇓cris (x <- SB.sandbox (msk_scp scp msk_true)
        (option_Assume (Γ := Γ) («Σ» := «Σ») (α := α) (β := β) N) ;;
        k_t x)) →
    ✓ res_s →
    ((Own res_s : iProp «Σ») ⊢ iprop(|==> (Own res_t ∗ Priv))) →
    (∀ (res_t1 res_s1 : GRAUR «Σ»), ✓ res_s1 →
      ((Own res_s1 : iProp «Σ») ⊢ iprop(|==> (Own res_t1 ∗ Priv))) →
      gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) r g
        (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR p_s p_t
        (interpThread prog_s tid_s (tp_s.set tid_s (⇓cris (k_s ())))
          (st_s, res_s1))
        (interpThread prog_t tid_t (tp_t.set tid_t (⇓cris (k_t ())))
          (st_t, res_t1))) →
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) r g
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR p_s p_t
      (interpThread prog_s tid_s tp_s (st_s, res_s))
      (interpThread prog_t tid_t tp_t (st_t, res_t)) := by
  intro Hin_s Hin_t Hres Hview Hk
  cases N with
  | none =>
      have Hs : tp_s[tid_s]? = some (⇓cris (k_s ())) := by
        simpa [option_Assume, SBRed.ret, itreeS.bind_ret_l] using Hin_s
      have Ht : tp_t[tid_t]? = some (⇓cris (k_t ())) := by
        simpa [option_Assume, SBRed.ret, itreeS.bind_ret_l] using Hin_t
      have Hsset : tp_s.set tid_s (⇓cris (k_s ())) = tp_s := list_set_id tp_s Hs
      have Htset : tp_t.set tid_t (⇓cris (k_t ())) = tp_t := list_set_id tp_t Ht
      have Hsim := Hk res_t res_s Hres Hview
      rw [Hsset, Htset] at Hsim
      exact Hsim
  | some N =>
      let P : iProp «Σ» := winv (α := α) (β := β) ((↑N : CoPset), (↑N : CoPset))
      have Hs : tp_s[tid_s]? = some (⇓cris (crisAssume P k_s)) := by
        simpa [P, option_Assume, SBRed.bind, SBRed.ret, SBRed.vis,
          itreeS.trigger, ITree.trigger, crisAssume, subevent_ag_cris_eq,
          msk_scp, msk_true, SB.msk_default, itreeS.bind_bind,
          itreeS.bind_ret_l] using Hin_s
      have Ht : tp_t[tid_t]? = some (⇓cris (crisAssume P k_t)) := by
        simpa [P, option_Assume, SBRed.bind, SBRed.ret, SBRed.vis,
          itreeS.trigger, ITree.trigger, crisAssume, subevent_ag_cris_eq,
          msk_scp, msk_true, SB.msk_default, itreeS.bind_bind,
          itreeS.bind_ret_l] using Hin_t
      refine gsim_Assume_both_view (Γ := Γ) (α := α) (β := β) (τ := τ)
        Priv P RR p_s p_t st_s st_t
        prog_s prog_t tid_s tid_t tp_s tp_t k_s k_t res_t res_s
        Hs Ht Hres Hview ?_
      intro res_t1 res_s1 Hres_s1 Hview1
      exact GSimAux.gsim_flag (smj_le_top p_s) (smj_le_top p_t)
        (Hk res_t1 res_s1 Hres_s1 Hview1)

omit hsub hinv hcris hsch in
private theorem sandbox_impossibleU_eq (msk : emask.{g+1} «Σ») {R : Type r} :
    SB.sandbox msk (impossibleU (E := crisE.{g+1} «Σ») (A := R)) =
      impossibleU (E := crisE.{g+1} «Σ») (A := R) := by
  unfold impossibleU
  rw [bind_trigger_vis]
  unfold itreeS.vis
  rw [SBRed.vis]
  simp [SB.msk_default, subevent_core_cris_eq]
  congr
  funext v
  exact False.elim v.down.down

omit hsch in
private theorem smod_impossibleU_eq (sp : specmap.{g+1} «Σ») {R : Type r} :
    SModTr.trans (Γ := Γ) (α := α) (β := β) sp
        (impossibleU (E := crisE.{g+1} «Σ») (A := R)) =
      impossibleU (E := crisE.{g+1} «Σ») (A := R) := by
  unfold impossibleU
  rw [SRed.bind]
  rw [SRed.core]
  apply congrArg (fun k => ITree.bind
    (trigger (E := coreE.{g+1}) (F := crisE.{g+1} «Σ») (EventProp.{g+1} False)
      (coreE.Take (EventProp.{g+1} False))) k)
  funext h
  exact False.elim h.down.down

omit hsub hinv hcris hsch in
private theorem sandbox_pure_call_bind {V : Type (g+2)} {R : Type r}
    (ev : callE.{g+1} V) (ktr : V → itree (crisE.{g+1} «Σ») R) :
    SB.sandbox (msk_pure («Σ» := «Σ»)) (strigger ev >>= ktr) =
      impossibleU (E := crisE.{g+1} «Σ») (A := R) := by
  cases ev <;>
    simp [itreeS.trigger, ITree.trigger, SBRed.bind, SBRed.vis,
      subevent_call_cris_eq, msk_pure, SB.msk_default]
  all_goals
    unfold impossibleU
    rw [bind_trigger_vis]
    unfold itreeS.vis
    rw [itreeS.bind_vis]
    congr
    funext v
    exact False.elim v.down.down

omit hsub hinv hcris hsch in
private theorem sandbox_pure_pg_bind {V : Type (g+2)} {R : Type r}
    (ev : pgE.{g+1} V) (ktr : V → itree (crisE.{g+1} «Σ») R) :
    SB.sandbox (msk_pure («Σ» := «Σ»)) (strigger ev >>= ktr) =
      impossibleU (E := crisE.{g+1} «Σ») (A := R) := by
  cases ev <;>
    simp [itreeS.trigger, ITree.trigger, SBRed.bind, SBRed.vis,
      subevent_pg_cris_eq, msk_pure, SB.msk_default]
  all_goals
    unfold impossibleU
    rw [bind_trigger_vis]
    unfold itreeS.vis
    rw [itreeS.bind_vis]
    congr
    funext v
    exact False.elim v.down.down

private def jobsBothViewRel (Priv : iProp «Σ»)
    {r g : GSimRel.{g+1,g+2,g+2}}
    (RR : threadRet.{g+1} «Σ» → threadRet.{g+1} «Σ» → Prop)
    (st_s st_t : GMap key (Option Any.t.{g+1}))
    (prog_s prog_t : lmodProg.{g+1} «Σ»)
    (tid_s tid_t : Nat) (tp_s tp_t : List (lmodThread.{g+1} «Σ»))
    (sp : specmap.{g+1} «Σ»)
    (k_s k_t : SAny.t.{g} ⊕ SAny.t.{g} → Citree.{g+1} (crisE.{g+1} «Σ»)
      Any.t.{g+1})
    (mn : String) : GSimRel.{g+1,g+2,g+2} :=
  fun R_src R_tgt RR' ps pt itr_src itr_tgt =>
    ∃ hRsrc : R_src = threadRet.{g+1} «Σ»,
    ∃ hRtgt : R_tgt = threadRet.{g+1} «Σ»,
    HEq RR' RR ∧
    ∃ (job : itree (crisE.{g+1} «Σ») (SAny.t.{g} ⊕ SAny.t.{g}))
      (res_t res_s : GRAUR «Σ»),
      ps = smj_bot ∧ pt = smj_bot ∧
      HEq itr_src
        (interpThread prog_s tid_s
          (tp_s.set tid_s
            (⇓cris (x <- SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
              (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
                (SB.sandbox msk_pure job));; k_s x)))
          (st_s, res_s)) ∧
      HEq itr_tgt
        (interpThread prog_t tid_t
          (tp_t.set tid_t
            (⇓cris (x <- SB.sandbox (msk_scp (HelpingOff.scopes mn) msk_true)
              (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
                (SB.sandbox msk_pure job));; k_t x)))
          (st_t, res_t)) ∧
      ✓ res_s ∧
      ((Own res_s : iProp «Σ») ⊢ iprop(|==> (Own res_t ∗ Priv))) ∧
      (∀ (res_t1 res_s1 : GRAUR «Σ»)
        (ret : SAny.t.{g} ⊕ SAny.t.{g}), ✓ res_s1 →
        ((Own res_s1 : iProp «Σ») ⊢ iprop(|==> (Own res_t1 ∗ Priv))) →
        gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) r g
          (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR smj_bot smj_bot
          (interpThread prog_s tid_s (tp_s.set tid_s (⇓cris (k_s ret)))
            (st_s, res_s1))
          (interpThread prog_t tid_t (tp_t.set tid_t (⇓cris (k_t ret)))
            (st_t, res_t1)))

@[rocq_alias gsim_jobs_both_view]
theorem gsim_jobs_both_view (Priv : iProp «Σ»)
    (job : itree (crisE.{g+1} «Σ») (SAny.t.{g} ⊕ SAny.t.{g}))
    {r g : GSimRel.{g+1,g+2,g+2}}
    (RR : threadRet.{g+1} «Σ» → threadRet.{g+1} «Σ» → Prop)
    (st_s st_t : GMap key (Option Any.t.{g+1}))
    (prog_s prog_t : lmodProg.{g+1} «Σ»)
    (tid_s tid_t : Nat) (tp_s tp_t : List (lmodThread.{g+1} «Σ»))
    (sp : specmap.{g+1} «Σ»)
    (k_s k_t : SAny.t.{g} ⊕ SAny.t.{g} → Citree.{g+1} (crisE.{g+1} «Σ»)
      Any.t.{g+1})
    (res_t res_s : GRAUR «Σ») (mn : String) :
    tid_s < tp_s.length →
    tid_t < tp_t.length →
    ✓ res_s →
    ((Own res_s : iProp «Σ») ⊢ iprop(|==> (Own res_t ∗ Priv))) →
    (∀ (res_t1 res_s1 : GRAUR «Σ»)
      (ret : SAny.t.{g} ⊕ SAny.t.{g}), ✓ res_s1 → ((Own res_s1 : iProp «Σ») ⊢ iprop(|==> (Own res_t1 ∗ Priv))) →
      gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) r g
        (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR smj_bot smj_bot
        (interpThread prog_s tid_s (tp_s.set tid_s (⇓cris (k_s ret)))
          (st_s, res_s1))
        (interpThread prog_t tid_t (tp_t.set tid_t (⇓cris (k_t ret)))
          (st_t, res_t1))) →
    gpaco7 (@_gsim.{g+1,g+2,g+2}) (cpn7 (@_gsim.{g+1,g+2,g+2})) r g
      (threadRet.{g+1} «Σ») (threadRet.{g+1} «Σ») RR smj_bot smj_bot
      (interpThread prog_s tid_s
        (tp_s.set tid_s
          (⇓cris (x <- SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
            (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
              (SB.sandbox msk_pure job));; k_s x)))
        (st_s, res_s))
      (interpThread prog_t tid_t
        (tp_t.set tid_t
          (⇓cris (x <- SB.sandbox (msk_scp (HelpingOff.scopes mn) msk_true)
            (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
              (SB.sandbox msk_pure job));; k_t x)))
        (st_t, res_t)) := by
  intro Hlen_s Hlen_t Hres Hview Hk
  _paco_gcofix_using (Paco.gpaco7_cofix (gf_mon := gsim_mon)
      (l := jobsBothViewRel (Γ := Γ) (α := α) (β := β) (τ := τ) (r := r) (g := g)
        Priv RR st_s st_t prog_s prog_t tid_s tid_t tp_s tp_t sp k_s k_t mn))
    with rr as CIH
  case obg =>
    rename_i LEg
    intro R_src R_tgt RR' ps pt itr_src itr_tgt Hrel
    rcases Hrel with
      ⟨hRsrc, hRtgt, hRR, job, res_t, res_s, hps, hpt, hsrc, htgt, Hres, Hview, Hk⟩
    cases hRsrc
    cases hRtgt
    cases hRR
    cases hps
    cases hpt
    cases hsrc
    cases htgt
    rcases case_itrH job with
      ⟨ret, Hjob⟩ | ⟨job', Hjob⟩ | Hrest
    · subst job
      have Hsrcnorm :
          (⇓cris (x <- SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
            (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
              (SB.sandbox msk_pure (Ret (E := crisE.{g+1} «Σ») ret)));; k_s x)) =
            ⇓cris (k_s ret) := by
        simp [SBRed.ret, SRed.ret, itreeS.bind_ret_l]
      have Htgtnorm :
          (⇓cris (x <- SB.sandbox (msk_scp (HelpingOff.scopes mn) msk_true)
            (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
              (SB.sandbox msk_pure (Ret (E := crisE.{g+1} «Σ») ret)));; k_t x)) =
            ⇓cris (k_t ret) := by
        simp [SBRed.ret, SRed.ret, itreeS.bind_ret_l]
      rw [Hsrcnorm, Htgtnorm]
      exact Paco.gpaco7_mon (Hk res_t res_s ret Hres Hview)
        (by intro R0 R1 RR ps pt isrc itgt h; exact h) LEg
    · subst job
      let next_s : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
        x <- SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
            (SB.sandbox msk_pure job'));; k_s x
      let next_t : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
        x <- SB.sandbox (msk_scp (HelpingOff.scopes mn) msk_true)
          (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
            (SB.sandbox msk_pure job'));; k_t x
      have His :
          (tp_s.set tid_s
            (⇓cris (x <- SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
              (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
                (SB.sandbox msk_pure (Tau job')));; k_s x)))[tid_s]? =
            some (⇓cris (Tau next_s)) := by
        simp [List.getElem?_set_self Hlen_s, next_s, SBRed.tau, SRed.tau, Red.tau,
          itreeS.bind_tau]
      have Hit :
          (tp_t.set tid_t
            (⇓cris (x <- SB.sandbox (msk_scp (HelpingOff.scopes mn) msk_true)
              (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
                (SB.sandbox msk_pure (Tau job')));; k_t x)))[tid_t]? =
            some (⇓cris (Tau next_t)) := by
        simp [List.getElem?_set_self Hlen_t, next_t, SBRed.tau, SRed.tau, Red.tau,
          itreeS.bind_tau]
      refine gsim_tau_src (Hi := His) ?_
      rw [List.set_set]
      refine gsim_tau_tgt (Hi := Hit) ?_
      rw [List.set_set]
      apply Paco.gpaco7_step (gf_mon := gsim_mon)
      apply _gsim.gsim_progress (ps0 := smj_bot) (pt0 := smj_bot)
      · gbase
        apply CIH
        refine ⟨rfl, rfl, HEq.rfl, job', res_t, res_s, rfl, rfl, HEq.rfl,
          HEq.rfl, Hres, Hview, Hk⟩
      · rfl
      · rfl
    · rcases Hrest with
        ⟨P, job', Hjob⟩ | ⟨radd, ktr, Hjob⟩ | ⟨P, job', Hjob⟩ |
        ⟨V, c, ktr, Hjob⟩ | ⟨V, s, ktr, Hjob⟩ | ⟨V, e, ktr, Hjob⟩
      · subst job
        let next_s : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
          x <- SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
            (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
              (SB.sandbox msk_pure job'));; k_s x
        let next_t : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
          x <- SB.sandbox (msk_scp (HelpingOff.scopes mn) msk_true)
            (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
              (SB.sandbox msk_pure job'));; k_t x
        have His :
            (tp_s.set tid_s
              (⇓cris (x <- SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
                  (SB.sandbox msk_pure (strigger (agE.Assume P) ;;; job')));;
                k_s x)))[tid_s]? =
              some (⇓cris (crisAssume P (fun _ => next_s))) := by
          simp only [List.getElem?_set_self Hlen_s, Option.some.injEq]
          simp only [itreeS.trigger, ITree.trigger]
          rw [SBRed.bind]
          rw [SBRed.vis]
          simp only [subevent_ag_cris_eq, msk_pure, SB.msk_default, Bool.true_or,
            Bool.cond_true, SBRed.ret]
          rw [SRed.bind]
          rw [← subevent_ag_cris_eq (agE.Assume P)]
          rw [SRed.vis_agE]
          rw [SBRed.bind]
          rw [SBRed.vis]
          simp only [subevent_ag_cris_eq, msk_scp, msk_true, SB.msk_default,
            Bool.true_or, Bool.cond_true, crisAssume, next_s, itreeS.trigger, ITree.trigger,
            SRed.ret, SBRed.ret, itreeS.bind_bind]
        have Hit :
            (tp_t.set tid_t
              (⇓cris (x <- SB.sandbox (msk_scp (HelpingOff.scopes mn) msk_true)
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
                  (SB.sandbox msk_pure (strigger (agE.Assume P) ;;; job')));;
                k_t x)))[tid_t]? =
              some (⇓cris (crisAssume P (fun _ => next_t))) := by
          simp only [List.getElem?_set_self Hlen_t, Option.some.injEq]
          simp only [itreeS.trigger, ITree.trigger]
          rw [SBRed.bind]
          rw [SBRed.vis]
          simp only [subevent_ag_cris_eq, msk_pure, SB.msk_default, Bool.true_or,
            Bool.cond_true, SBRed.ret]
          rw [SRed.bind]
          rw [← subevent_ag_cris_eq (agE.Assume P)]
          rw [SRed.vis_agE]
          rw [SBRed.bind]
          rw [SBRed.vis]
          simp only [subevent_ag_cris_eq, msk_scp, msk_true, SB.msk_default,
            Bool.true_or, Bool.cond_true, crisAssume, next_t, itreeS.trigger, ITree.trigger,
            SRed.ret, SBRed.ret, itreeS.bind_bind]
        refine gsim_Assume_src (Hi := His) ?_
        intro res_s1 Hres_s1
        rw [List.set_set]
        rcases Own_bupd_split Hres_s1.2 Hres_s1.1 with
          ⟨res_p, res_f, Hsplit, Hres_p, Hres_f, Hsplit_valid⟩
        have Hres_t1 : ✓ (res_t • res_p) := by
          apply Own_wand_valid (a1 := res_s1)
          · iintro Hrs1
            imod Hsplit $$ Hrs1 with ⟨Hp, Hf⟩
            ihave Hrs := Hres_f $$ Hf
            imod Hview $$ Hrs with ⟨Ht, Hpriv⟩
            imodintro
            rw [Own_op]
            isplitl [Ht]
            · iexact Ht
            · iexact Hp
          · exact Hres_s1.1
        refine gsim_Assume_tgt (Hi := Hit) ?_
        refine ⟨res_t • res_p, Hres_t1, ?_, ?_⟩
        · rw [Own_op]
          iintro ⟨Ht, Hp⟩
          imodintro
          isplitl [Hp]
          · iapply Hres_p
            iexact Hp
          · iexact Ht
        rw [List.set_set]
        apply Paco.gpaco7_step (gf_mon := gsim_mon)
        apply _gsim.gsim_progress (ps0 := smj_bot) (pt0 := smj_bot)
        · gbase
          apply CIH
          refine ⟨rfl, rfl, HEq.rfl, job', res_t • res_p, res_s1, rfl, rfl,
            HEq.rfl, HEq.rfl, Hres_s1.1, ?_, Hk⟩
          iintro Hrs1
          imod Hsplit $$ Hrs1 with ⟨Hp, Hf⟩
          ihave Hrs := Hres_f $$ Hf
          imod Hview $$ Hrs with ⟨Ht, Hpriv⟩
          imodintro
          rw [Own_op]
          isplitl [Ht Hp]
          · isplitl [Ht]
            · iexact Ht
            · iexact Hp
          · iexact Hpriv
        · rfl
        · rfl
      · subst job
        let nextJob : itree (crisE.{g+1} «Σ») (SAny.t.{g} ⊕ SAny.t.{g}) :=
          ktr PUnit.unit
        let next_s : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
          x <- SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
            (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
              (SB.sandbox msk_pure nextJob));; k_s x
        let next_t : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
          x <- SB.sandbox (msk_scp (HelpingOff.scopes mn) msk_true)
            (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
              (SB.sandbox msk_pure nextJob));; k_t x
        have His :
            (tp_s.set tid_s
              (⇓cris (x <- SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
                  (SB.sandbox msk_pure (strigger (agE.AssumeRes radd) >>= ktr)));;
                k_s x)))[tid_s]? =
              some (⇓cris (crisAssumeRes radd (fun _ => next_s))) := by
          simp only [List.getElem?_set_self Hlen_s, Option.some.injEq]
          simp only [itreeS.trigger, ITree.trigger]
          rw [SBRed.bind]
          rw [SBRed.vis]
          simp only [subevent_ag_cris_eq, msk_pure, SB.msk_default, Bool.true_or,
            Bool.cond_true, SBRed.ret]
          rw [SRed.bind]
          rw [← subevent_ag_cris_eq (agE.AssumeRes radd)]
          rw [SRed.vis_agE]
          rw [SBRed.bind]
          rw [SBRed.vis]
          simp [subevent_ag_cris_eq, msk_scp, msk_true, SB.msk_default,
            crisAssumeRes, next_s, nextJob, itreeS.trigger, ITree.trigger,
            SRed.ret, SBRed.ret, itreeS.bind_bind]
        have Hit :
            (tp_t.set tid_t
              (⇓cris (x <- SB.sandbox (msk_scp (HelpingOff.scopes mn) msk_true)
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
                  (SB.sandbox msk_pure (strigger (agE.AssumeRes radd) >>= ktr)));;
                k_t x)))[tid_t]? =
              some (⇓cris (crisAssumeRes radd (fun _ => next_t))) := by
          simp only [List.getElem?_set_self Hlen_t, Option.some.injEq]
          simp only [itreeS.trigger, ITree.trigger]
          rw [SBRed.bind]
          rw [SBRed.vis]
          simp only [subevent_ag_cris_eq, msk_pure, SB.msk_default, Bool.true_or,
            Bool.cond_true, SBRed.ret]
          rw [SRed.bind]
          rw [← subevent_ag_cris_eq (agE.AssumeRes radd)]
          rw [SRed.vis_agE]
          rw [SBRed.bind]
          rw [SBRed.vis]
          simp [subevent_ag_cris_eq, msk_scp, msk_true, SB.msk_default,
            crisAssumeRes, next_t, nextJob, itreeS.trigger, ITree.trigger,
            SRed.ret, SBRed.ret, itreeS.bind_bind]
        refine gsim_AssumeRes_src (Hi := His) ?_
        intro Hres2
        rw [List.set_set]
        have Hview2 :
            (Own (radd • res_s) : iProp «Σ») ⊢
              iprop(|==> (Own (radd • res_t) ∗ Priv)) := by
          rw [Own_op, Own_op]
          iintro ⟨Hradd, Hrs⟩
          imod Hview $$ Hrs with ⟨Hrt, Hpriv⟩
          imodintro
          isplitl [Hradd Hrt]
          · isplitl [Hradd]
            · iexact Hradd
            · iexact Hrt
          · iexact Hpriv
        have Hres_t2 : ✓ (radd • res_t) :=
          Own_wand_valid (a1 := radd • res_s) (a2 := radd • res_t) (by
            iintro Hrs
            imod Hview2 $$ Hrs with ⟨Hrt, Hpriv⟩
            imodintro
            iexact Hrt) Hres2
        refine gsim_AssumeRes_tgt (Hi := Hit) ?_
        refine ⟨Hres_t2, ?_⟩
        rw [List.set_set]
        apply Paco.gpaco7_step (gf_mon := gsim_mon)
        apply _gsim.gsim_progress (ps0 := smj_bot) (pt0 := smj_bot)
        · gbase
          apply CIH
          refine ⟨rfl, rfl, HEq.rfl, nextJob, radd • res_t, radd • res_s, rfl,
            rfl, HEq.rfl, HEq.rfl, Hres2, Hview2, Hk⟩
        · rfl
        · rfl
      · subst job
        let next_s : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
          x <- SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
            (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
              (SB.sandbox msk_pure job'));; k_s x
        let next_t : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
          x <- SB.sandbox (msk_scp (HelpingOff.scopes mn) msk_true)
            (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
              (SB.sandbox msk_pure job'));; k_t x
        have His :
            (tp_s.set tid_s
              (⇓cris (x <- SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
                  (SB.sandbox msk_pure (strigger (agE.Guarantee P) ;;; job')));;
                k_s x)))[tid_s]? =
              some (⇓cris (crisGuarantee P (fun _ => next_s))) := by
          simp only [List.getElem?_set_self Hlen_s, Option.some.injEq]
          simp only [itreeS.trigger, ITree.trigger]
          rw [SBRed.bind]
          rw [SBRed.vis]
          simp only [subevent_ag_cris_eq, msk_pure, SB.msk_default, Bool.true_or,
            Bool.cond_true, SBRed.ret]
          rw [SRed.bind]
          rw [← subevent_ag_cris_eq (agE.Guarantee P)]
          rw [SRed.vis_agE]
          rw [SBRed.bind]
          rw [SBRed.vis]
          simp only [subevent_ag_cris_eq, msk_scp, msk_true, SB.msk_default,
            Bool.true_or, Bool.cond_true, crisGuarantee, next_s, itreeS.trigger, ITree.trigger,
            SRed.ret, SBRed.ret, itreeS.bind_bind]
        have Hit :
            (tp_t.set tid_t
              (⇓cris (x <- SB.sandbox (msk_scp (HelpingOff.scopes mn) msk_true)
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
                  (SB.sandbox msk_pure (strigger (agE.Guarantee P) ;;; job')));;
                k_t x)))[tid_t]? =
              some (⇓cris (crisGuarantee P (fun _ => next_t))) := by
          simp only [List.getElem?_set_self Hlen_t, Option.some.injEq]
          simp only [itreeS.trigger, ITree.trigger]
          rw [SBRed.bind]
          rw [SBRed.vis]
          simp only [subevent_ag_cris_eq, msk_pure, SB.msk_default, Bool.true_or,
            Bool.cond_true, SBRed.ret]
          rw [SRed.bind]
          rw [← subevent_ag_cris_eq (agE.Guarantee P)]
          rw [SRed.vis_agE]
          rw [SBRed.bind]
          rw [SBRed.vis]
          simp only [subevent_ag_cris_eq, msk_scp, msk_true, SB.msk_default,
            Bool.true_or, Bool.cond_true, crisGuarantee, next_t, itreeS.trigger, ITree.trigger,
            SRed.ret, SBRed.ret, itreeS.bind_bind]
        refine gsim_Guarantee_tgt (Hi := Hit) ?_
        intro res_t1 Hres_t1
        rw [List.set_set]
        have Hsrc :
            (Own res_s : iProp «Σ») ⊢
              iprop(|==> (P ∗ (Own res_t1 ∗ Priv))) := by
          iintro Hrs
          imod Hview $$ Hrs with ⟨Hrt, Hpriv⟩
          imod Hres_t1.2 $$ Hrt with ⟨HP, Hrt⟩
          imodintro
          isplitl [HP]
          · iexact HP
          · isplitl [Hrt]
            · iexact Hrt
            · iexact Hpriv
        rcases Own_bupd_split Hsrc Hres with
          ⟨res_p, res_s1, Hsplit, Hres_p, Hview1, Hsplit_valid⟩
        have Hres_s1 : ✓ res_s1 := Discrete.CMRA.valid_op_right Hsplit_valid
        refine gsim_Guarantee_src (Hi := His) ?_
        refine ⟨res_s1, Hres_s1, ?_, ?_⟩
        · iintro Hrs
          imod Hsplit $$ Hrs with ⟨Hp, Hrs1⟩
          imodintro
          isplitl [Hp]
          · iapply Hres_p
            iexact Hp
          · iexact Hrs1
        rw [List.set_set]
        apply Paco.gpaco7_step (gf_mon := gsim_mon)
        apply _gsim.gsim_progress (ps0 := smj_bot) (pt0 := smj_bot)
        · gbase
          apply CIH
          refine ⟨rfl, rfl, HEq.rfl, job', res_t1, res_s1, rfl, rfl, HEq.rfl,
            HEq.rfl, Hres_s1, ?_, Hk⟩
          iintro Hrs1
          imodintro
          iapply Hview1
          iexact Hrs1
        · rfl
        · rfl
      · subst job
        refine gsim_Take_src (X := EventProp.{g+1} False)
            (k := fun h => False.elim h.down.down) (Hi := ?_) ?_
        · simp only [List.getElem?_set_self Hlen_s, Option.some.injEq]
          rw [sandbox_pure_call_bind (ev := c) (ktr := ktr)]
          rw [smod_impossibleU_eq (Γ := Γ) (α := α) (β := β) (sp := sp)]
          rw [sandbox_impossibleU_eq (msk := msk_scp (HelpingOn.scopes mn) msk_true)]
          rw [impossibleU_bind]
          unfold impossibleU
          rw [bind_trigger_vis]
          unfold crisTake crisCore
          rw [bind_trigger_vis]
        · intro h
          exact False.elim h.down.down
      · subst job
        refine gsim_Take_src (X := EventProp.{g+1} False)
            (k := fun h => False.elim h.down.down) (Hi := ?_) ?_
        · simp only [List.getElem?_set_self Hlen_s, Option.some.injEq]
          rw [sandbox_pure_pg_bind (ev := s) (ktr := ktr)]
          rw [smod_impossibleU_eq (Γ := Γ) (α := α) (β := β) (sp := sp)]
          rw [sandbox_impossibleU_eq (msk := msk_scp (HelpingOn.scopes mn) msk_true)]
          rw [impossibleU_bind]
          unfold impossibleU
          rw [bind_trigger_vis]
          unfold crisTake crisCore
          rw [bind_trigger_vis]
        · intro h
          exact False.elim h.down.down
      · subst job
        cases e with
        | Choose =>
            let next_s (x : V) : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
              y <- SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
                  (SB.sandbox msk_pure (ktr x)));; k_s y
            let next_t (x : V) : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
              y <- SB.sandbox (msk_scp (HelpingOff.scopes mn) msk_true)
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
                  (SB.sandbox msk_pure (ktr x)));; k_t y
            have His :
                (tp_s.set tid_s
                  (⇓cris (x <- SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
                    (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
                      (SB.sandbox msk_pure (strigger (coreE.Choose V) >>= ktr)));;
                    k_s x)))[tid_s]? =
                  some (⇓cris (crisChoose V next_s)) := by
              simp only [List.getElem?_set_self Hlen_s, Option.some.injEq]
              simp only [itreeS.trigger, ITree.trigger]
              rw [SBRed.bind]
              rw [SBRed.vis]
              simp only [subevent_core_cris_eq, msk_pure, SB.msk_default,
                Bool.true_or, Bool.cond_true, SBRed.ret]
              rw [SRed.bind]
              rw [← subevent_core_cris_eq (coreE.Choose V)]
              rw [SRed.vis_coreE]
              rw [SBRed.bind]
              rw [SBRed.vis]
              simp only [subevent_core_cris_eq, msk_scp, msk_true, SB.msk_default,
                Bool.true_or, Bool.cond_true, crisChoose, crisCore, next_s, itreeS.trigger,
                ITree.trigger, SRed.ret, SBRed.ret, itreeS.bind_bind]
            have Hit :
                (tp_t.set tid_t
                  (⇓cris (x <- SB.sandbox (msk_scp (HelpingOff.scopes mn) msk_true)
                    (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
                      (SB.sandbox msk_pure (strigger (coreE.Choose V) >>= ktr)));;
                    k_t x)))[tid_t]? =
                  some (⇓cris (crisChoose V next_t)) := by
              simp only [List.getElem?_set_self Hlen_t, Option.some.injEq]
              simp only [itreeS.trigger, ITree.trigger]
              rw [SBRed.bind]
              rw [SBRed.vis]
              simp only [subevent_core_cris_eq, msk_pure, SB.msk_default,
                Bool.true_or, Bool.cond_true, SBRed.ret]
              rw [SRed.bind]
              rw [← subevent_core_cris_eq (coreE.Choose V)]
              rw [SRed.vis_coreE]
              rw [SBRed.bind]
              rw [SBRed.vis]
              simp only [subevent_core_cris_eq, msk_scp, msk_true, SB.msk_default,
                Bool.true_or, Bool.cond_true, crisChoose, crisCore, next_t, itreeS.trigger,
                ITree.trigger, SRed.ret, SBRed.ret, itreeS.bind_bind]
            refine gsim_Choose_tgt (X := V) (Hi := Hit) ?_
            intro x
            rw [List.set_set]
            refine gsim_Choose_src (X := V) (Hi := His) ?_
            refine ⟨x, ?_⟩
            rw [List.set_set]
            apply Paco.gpaco7_step (gf_mon := gsim_mon)
            apply _gsim.gsim_progress (ps0 := smj_bot) (pt0 := smj_bot)
            · gbase
              apply CIH
              refine ⟨rfl, rfl, HEq.rfl, ktr x, res_t, res_s, rfl, rfl, HEq.rfl,
                HEq.rfl, Hres, Hview, Hk⟩
            · rfl
            · rfl
        | Take =>
            let next_s (x : V) : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
              y <- SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
                  (SB.sandbox msk_pure (ktr x)));; k_s y
            let next_t (x : V) : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
              y <- SB.sandbox (msk_scp (HelpingOff.scopes mn) msk_true)
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
                  (SB.sandbox msk_pure (ktr x)));; k_t y
            have His :
                (tp_s.set tid_s
                  (⇓cris (x <- SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
                    (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
                      (SB.sandbox msk_pure (strigger (coreE.Take V) >>= ktr)));;
                    k_s x)))[tid_s]? =
                  some (⇓cris (crisTake V next_s)) := by
              simp only [List.getElem?_set_self Hlen_s, Option.some.injEq]
              simp only [itreeS.trigger, ITree.trigger]
              rw [SBRed.bind]
              rw [SBRed.vis]
              simp only [subevent_core_cris_eq, msk_pure, SB.msk_default,
                Bool.true_or, Bool.cond_true, SBRed.ret]
              rw [SRed.bind]
              rw [← subevent_core_cris_eq (coreE.Take V)]
              rw [SRed.vis_coreE]
              rw [SBRed.bind]
              rw [SBRed.vis]
              simp only [subevent_core_cris_eq, msk_scp, msk_true, SB.msk_default,
                Bool.true_or, Bool.cond_true, crisTake, crisCore, next_s, itreeS.trigger,
                ITree.trigger, SRed.ret, SBRed.ret, itreeS.bind_bind]
            have Hit :
                (tp_t.set tid_t
                  (⇓cris (x <- SB.sandbox (msk_scp (HelpingOff.scopes mn) msk_true)
                    (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
                      (SB.sandbox msk_pure (strigger (coreE.Take V) >>= ktr)));;
                    k_t x)))[tid_t]? =
                  some (⇓cris (crisTake V next_t)) := by
              simp only [List.getElem?_set_self Hlen_t, Option.some.injEq]
              simp only [itreeS.trigger, ITree.trigger]
              rw [SBRed.bind]
              rw [SBRed.vis]
              simp only [subevent_core_cris_eq, msk_pure, SB.msk_default,
                Bool.true_or, Bool.cond_true, SBRed.ret]
              rw [SRed.bind]
              rw [← subevent_core_cris_eq (coreE.Take V)]
              rw [SRed.vis_coreE]
              rw [SBRed.bind]
              rw [SBRed.vis]
              simp only [subevent_core_cris_eq, msk_scp, msk_true, SB.msk_default,
                Bool.true_or, Bool.cond_true, crisTake, crisCore, next_t, itreeS.trigger,
                ITree.trigger, SRed.ret, SBRed.ret, itreeS.bind_bind]
            refine gsim_Take_src (X := V) (Hi := His) ?_
            intro x
            rw [List.set_set]
            refine gsim_Take_tgt (X := V) (Hi := Hit) ?_
            refine ⟨x, ?_⟩
            rw [List.set_set]
            apply Paco.gpaco7_step (gf_mon := gsim_mon)
            apply _gsim.gsim_progress (ps0 := smj_bot) (pt0 := smj_bot)
            · gbase
              apply CIH
              refine ⟨rfl, rfl, HEq.rfl, ktr x, res_t, res_s, rfl, rfl, HEq.rfl,
                HEq.rfl, Hres, Hview, Hk⟩
            · rfl
            · rfl
        | IO fn args =>
            let next_s (ret : V) : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
              y <- SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
                  (SB.sandbox msk_pure (ktr ret)));; k_s y
            let next_t (ret : V) : Citree.{g+1} (crisE.{g+1} «Σ») Any.t.{g+1} :=
              y <- SB.sandbox (msk_scp (HelpingOff.scopes mn) msk_true)
                (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
                  (SB.sandbox msk_pure (ktr ret)));; k_t y
            have His :
                (tp_s.set tid_s
                  (⇓cris (x <- SB.sandbox (msk_scp (HelpingOn.scopes mn) msk_true)
                    (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
                      (SB.sandbox msk_pure (strigger (coreE.IO fn args) >>= ktr)));;
                    k_s x)))[tid_s]? =
                  some (⇓cris (crisIO fn args next_s)) := by
              simp only [List.getElem?_set_self Hlen_s, Option.some.injEq]
              simp only [itreeS.trigger, ITree.trigger]
              rw [SBRed.bind]
              rw [SBRed.vis]
              simp only [subevent_core_cris_eq, msk_pure, SB.msk_default,
                Bool.true_or, Bool.cond_true, SBRed.ret]
              rw [SRed.bind]
              rw [← subevent_core_cris_eq (coreE.IO fn args)]
              rw [SRed.vis_coreE]
              rw [SBRed.bind]
              rw [SBRed.vis]
              simp only [subevent_core_cris_eq, msk_scp, msk_true, SB.msk_default,
                Bool.true_or, Bool.cond_true, crisIO, crisCore, next_s, itreeS.trigger,
                ITree.trigger, SRed.ret, SBRed.ret, itreeS.bind_bind]
            have Hit :
                (tp_t.set tid_t
                  (⇓cris (x <- SB.sandbox (msk_scp (HelpingOff.scopes mn) msk_true)
                    (SModTr.trans (Γ := Γ) (α := α) (β := β) sp
                      (SB.sandbox msk_pure (strigger (coreE.IO fn args) >>= ktr)));;
                    k_t x)))[tid_t]? =
                  some (⇓cris (crisIO fn args next_t)) := by
              simp only [List.getElem?_set_self Hlen_t, Option.some.injEq]
              simp only [itreeS.trigger, ITree.trigger]
              rw [SBRed.bind]
              rw [SBRed.vis]
              simp only [subevent_core_cris_eq, msk_pure, SB.msk_default,
                Bool.true_or, Bool.cond_true, SBRed.ret]
              rw [SRed.bind]
              rw [← subevent_core_cris_eq (coreE.IO fn args)]
              rw [SRed.vis_coreE]
              rw [SBRed.bind]
              rw [SBRed.vis]
              simp only [subevent_core_cris_eq, msk_scp, msk_true, SB.msk_default,
                Bool.true_or, Bool.cond_true, crisIO, crisCore, next_t, itreeS.trigger,
                ITree.trigger, SRed.ret, SBRed.ret, itreeS.bind_bind]
            refine gsim_IO (His := His) (Hit := Hit) ?_
            intro ret
            rw [List.set_set, List.set_set]
            apply Paco.gpaco7_step (gf_mon := gsim_mon)
            apply _gsim.gsim_progress (ps0 := smj_bot) (pt0 := smj_bot)
            · gbase
              apply CIH
              refine ⟨rfl, rfl, HEq.rfl, ktr ret, res_t, res_s, rfl, rfl,
                HEq.rfl, HEq.rfl, Hres, Hview, Hk⟩
            · rfl
            · rfl
  case a =>
    refine ⟨rfl, rfl, HEq.rfl, job, res_t, res_s, rfl, rfl, HEq.rfl, HEq.rfl,
      Hres, Hview, Hk⟩

end HelpingOnOffAux

export HelpingOnOffAux (
  gsim_Guarantee_both_view
  gsim_Assume_both_view
  gsim_AssumeRes_both_view
  gsim_option_Guarantee_both_view
  gsim_option_Assume_both_view
  gsim_jobs_both_view)

end
end CRIS
