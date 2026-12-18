/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Modules.Mod
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Module inlining (CRIS port)

Lean port of `theories/cancellation/MInline.v`.
-/

namespace CRIS

open itreeS
open Iris Iris.Discrete BI Iris.Std
open scoped itreeS.ITreeNotations

noncomputable section

/-- Coq `handle_callE`: one iteration step for inlining high-level calls. -/
@[rocq_alias handle_callE]
def handle_callE.{g,r} {«Σ» : GRA.{g+1}} {R : Type r}
    (prog : String → fbody.{g} «Σ»)
    (itr : itree (crisE.{g} «Σ») R) :
    itree (crisE.{g} «Σ»)
      (itree (crisE.{g} «Σ») R ⊕ R) :=
  match observe itr with
  | itreeF.RetF r => Ret (E := crisE.{g} «Σ») (Sum.inr r)
  | itreeF.TauF itr' =>
      Tau (Ret (E := crisE.{g} «Σ») (Sum.inl itr'))
  | itreeF.VisF (sum1.inr1 (sum1.inl1 c)) k =>
      match c with
      | callE.Call fn args =>
          Ret (E := crisE.{g} «Σ»)
            (Sum.inl (ITree.bind (prog fn args) (fun x : Any.t.{g} => Tau (k x))))
      | callE.Spawn fn args =>
          ITree.bind
            (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
              EventNat.{g} (callE.Spawn fn args))
            (fun v : EventNat.{g} => Ret (E := crisE.{g} «Σ») (Sum.inl (k v)))
      | callE.Yield tid =>
          ITree.bind
            (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
              EventUnit.{g} (callE.Yield tid))
            (fun v : EventUnit.{g} => Ret (E := crisE.{g} «Σ») (Sum.inl (k v)))
      | callE.GetTid =>
          ITree.bind
            (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
              EventNat.{g} callE.GetTid)
            (fun v : EventNat.{g} => Ret (E := crisE.{g} «Σ») (Sum.inl (k v)))
  | itreeF.VisF ev k =>
      ITree.bind
        (trigger (E := crisE.{g} «Σ») (F := crisE.{g} «Σ») _ ev)
        (fun v => Ret (E := crisE.{g} «Σ») (Sum.inl (k v)))

/-- Coq `sandboxed_prog`: lookup a module body and sandbox it. -/
@[rocq_alias sandboxed_prog]
def sandboxed_prog.{g} {«Σ» : GRA.{g+1}} (ms : Mod.t.{g} «Σ») (fn : String)
    (arg : Any.t.{g}) :
    Citree.{g} (crisE.{g} «Σ») Any.t.{g} :=
  ITree.bind
    (unwrapU (E := crisE.{g} «Σ») (X := mod_fnsem.{g} «Σ»)
      (PartialMap.get? (omap_id (Mod.fnsems ms)) (fname.funid fn)))
    (fun kb => SB.sandbox_body kb arg)

/-- Coq `inline_body`. -/
@[rocq_alias inline_body]
def inline_body.{g,r} {«Σ» : GRA.{g+1}} {R : Type r}
    (prog : String → fbody.{g} «Σ») :
    itree (crisE.{g} «Σ») R →
      itree (crisE.{g} «Σ») R :=
  ITree.iter (handle_callE.{g,r} (R := R) prog)

/-- Coq `inline_fsem`. -/
@[rocq_alias inline_fsem]
def inline_fsem.{g} {«Σ» : GRA.{g+1}} (ms : Mod.t.{g} «Σ»)
    (kb : mod_fnsem.{g} «Σ») :
    mod_fnsem.{g} «Σ» :=
  (msk_scp (Mod.scopes ms) msk_true,
    fun arg => inline_body (sandboxed_prog ms) (SB.sandbox_body kb arg))

namespace MInline

/-- Coq `MInline.inline`. -/
@[rocq_alias MInline.inline]
def inline.{g} {«Σ» : GRA.{g+1}} (ms : Mod.t.{g} «Σ») : Mod.t.{g} «Σ» :=
  { scopes := Mod.scopes ms
    fnsems := Std.ExtTreeMap.map (fun _ => Option.map (inline_fsem.{g} ms)) (Mod.fnsems ms)
    initial_st := Mod.initial_st ms
    sorted_scopes := Mod.sorted_scopes ms
    well_scoped_fns := by
      intro fn kb hlookup
      rw [lookup_omap_id] at hlookup
      change
        (Std.ExtTreeMap.map (fun _ => Option.map (inline_fsem.{g} ms))
          (Mod.fnsems ms))[fn]?.bind id = some kb at hlookup
      rw [Std.ExtTreeMap.getElem?_map] at hlookup
      cases hfn : (Mod.fnsems ms)[fn]? with
      | none =>
          simp [hfn] at hlookup
      | some opt =>
          cases opt with
          | none =>
              simp [hfn] at hlookup
          | some kb0 =>
              simp [hfn, inline_fsem] at hlookup
              subst kb
              constructor
              · intro k v hmsk
                unfold msk_scp msk_true at hmsk
                simp at hmsk
                exact (bool_decide_eq_true _).mp hmsk
              · intro k hmsk
                unfold msk_scp msk_true at hmsk
                simp at hmsk
                exact (bool_decide_eq_true _).mp hmsk
    well_scoped_init := Mod.well_scoped_init ms
    nodup_init := Mod.nodup_init ms }

end MInline

namespace MIRed

@[rocq_alias MIRed.ret]
theorem ret.{g,r} {«Σ» : GRA.{g+1}} {T : Type r}
    (prog : String → fbody.{g} «Σ») (x : T) :
    inline_body prog (Ret (E := crisE.{g} «Σ») x) =
      Ret (E := crisE.{g} «Σ») x := by
  unfold inline_body
  rw [itreeS.unfold_iter]
  change
    ITree.bind (Ret (E := crisE.{g} «Σ») (Sum.inr x)) _ =
      Ret (E := crisE.{g} «Σ») x
  rw [itreeS.bind_ret_l]
  rfl

@[rocq_alias MIRed.tau]
theorem tau.{g,r} {«Σ» : GRA.{g+1}} {T : Type r}
    (prog : String → fbody.{g} «Σ»)
    (t : itree (crisE.{g} «Σ») T) :
    inline_body prog (Tau t) =
      Tau (Tau (inline_body prog t)) := by
  unfold inline_body
  rw [itreeS.unfold_iter]
  change
    ITree.bind (Tau (Ret (E := crisE.{g} «Σ») (Sum.inl t))) _ =
      Tau (Tau (ITree.iter (handle_callE prog) t))
  rw [itreeS.bind_tau, itreeS.bind_ret_l]
  rfl

@[rocq_alias MIRed.spawn]
theorem spawn.{g,r} {«Σ» : GRA.{g+1}} {T : Type r}
    (prog : String → fbody.{g} «Σ») (fn : String) (args : Any.t.{g})
    (ktr : EventNat.{g} → itree (crisE.{g} «Σ») T) :
    inline_body prog
        (ITree.bind
          (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
            EventNat.{g} (callE.Spawn fn args))
          ktr) =
      ITree.bind
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} (callE.Spawn fn args))
        (fun x : EventNat.{g} => Tau (inline_body prog (ktr x))) := by
  rw [bind_trigger_vis]
  unfold inline_body
  rw [itreeS.unfold_iter]
  unfold handle_callE ITree.on_left itreeS.vis Vis
  change
    ITree.bind
      (ITree.bind
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} (callE.Spawn fn args))
        (fun v : EventNat.{g} => Ret (E := crisE.{g} «Σ») (Sum.inl (ktr v))))
      (fun lr => ITree.on_left lr (fun l => Tau (ITree.iter (handle_callE prog) l))) =
    ITree.bind
      (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
        EventNat.{g} (callE.Spawn fn args))
      (fun x : EventNat.{g} => Tau (ITree.iter (handle_callE prog) (ktr x)))
  rw [itreeS.bind_bind]
  apply congrArg
  funext x
  rw [itreeS.bind_ret_l]
  rfl

@[rocq_alias MIRed.yield]
theorem yield.{g,r} {«Σ» : GRA.{g+1}} {T : Type r}
    (prog : String → fbody.{g} «Σ») (tid : Nat)
    (ktr : EventUnit.{g} → itree (crisE.{g} «Σ») T) :
    inline_body prog
        (ITree.bind
          (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
            EventUnit.{g} (callE.Yield tid))
          ktr) =
      ITree.bind
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventUnit.{g} (callE.Yield tid))
        (fun x : EventUnit.{g} => Tau (inline_body prog (ktr x))) := by
  rw [bind_trigger_vis]
  unfold inline_body
  rw [itreeS.unfold_iter]
  unfold handle_callE ITree.on_left itreeS.vis Vis
  change
    ITree.bind
      (ITree.bind
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventUnit.{g} (callE.Yield tid))
        (fun v : EventUnit.{g} => Ret (E := crisE.{g} «Σ») (Sum.inl (ktr v))))
      (fun lr => ITree.on_left lr (fun l => Tau (ITree.iter (handle_callE prog) l))) =
    ITree.bind
      (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
        EventUnit.{g} (callE.Yield tid))
      (fun x : EventUnit.{g} => Tau (ITree.iter (handle_callE prog) (ktr x)))
  rw [itreeS.bind_bind]
  apply congrArg
  funext x
  rw [itreeS.bind_ret_l]
  rfl

@[rocq_alias MIRed.gettid]
theorem gettid.{g,r} {«Σ» : GRA.{g+1}} {T : Type r}
    (prog : String → fbody.{g} «Σ»)
    (ktr : EventNat.{g} → itree (crisE.{g} «Σ») T) :
    inline_body prog
        (ITree.bind
          (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
            EventNat.{g} callE.GetTid)
          ktr) =
      ITree.bind
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} callE.GetTid)
        (fun x : EventNat.{g} => Tau (inline_body prog (ktr x))) := by
  rw [bind_trigger_vis]
  unfold inline_body
  rw [itreeS.unfold_iter]
  unfold handle_callE ITree.on_left itreeS.vis Vis
  change
    ITree.bind
      (ITree.bind
        (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} callE.GetTid)
        (fun v : EventNat.{g} => Ret (E := crisE.{g} «Σ») (Sum.inl (ktr v))))
      (fun lr => ITree.on_left lr (fun l => Tau (ITree.iter (handle_callE prog) l))) =
    ITree.bind
      (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
        EventNat.{g} callE.GetTid)
      (fun x : EventNat.{g} => Tau (ITree.iter (handle_callE prog) (ktr x)))
  rw [itreeS.bind_bind]
  apply congrArg
  funext x
  rw [itreeS.bind_ret_l]
  rfl

@[rocq_alias MIRed.core]
theorem core.{g,r} {«Σ» : GRA.{g+1}} {T : Type r} {X : Type (g+1)}
    (prog : String → fbody.{g} «Σ») (ev : coreE.{g} X)
    (ktr : X → itree (crisE.{g} «Σ») T) :
    inline_body prog
        (ITree.bind
          (trigger (E := coreE.{g}) (F := crisE.{g} «Σ») X ev)
          ktr) =
      ITree.bind
        (trigger (E := coreE.{g}) (F := crisE.{g} «Σ») X ev)
        (fun x : X => Tau (inline_body prog (ktr x))) := by
  rw [bind_trigger_vis]
  unfold inline_body
  rw [itreeS.unfold_iter]
  unfold handle_callE ITree.on_left itreeS.vis Vis
  change
    ITree.bind
      (ITree.bind
        (trigger (E := crisE.{g} «Σ») (F := crisE.{g} «Σ») X
          (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») X ev))
        (fun v : X => Ret (E := crisE.{g} «Σ») (Sum.inl (ktr v))))
      (fun lr => ITree.on_left lr (fun l => Tau (ITree.iter (handle_callE prog) l))) =
    ITree.bind
      (trigger (E := coreE.{g}) (F := crisE.{g} «Σ») X ev)
      (fun x : X => Tau (ITree.iter (handle_callE prog) (ktr x)))
  rw [itreeS.bind_bind]
  apply congrArg
  funext x
  rw [itreeS.bind_ret_l]
  rfl

@[rocq_alias MIRed.pg]
theorem pg.{g,r} {«Σ» : GRA.{g+1}} {T : Type r} {X : Type (g+1)}
    (prog : String → fbody.{g} «Σ») (ev : pgE.{g} X)
    (ktr : X → itree (crisE.{g} «Σ») T) :
    inline_body prog
        (ITree.bind
          (trigger (E := pgE.{g}) (F := crisE.{g} «Σ») X ev)
          ktr) =
      ITree.bind
        (trigger (E := pgE.{g}) (F := crisE.{g} «Σ») X ev)
        (fun x : X => Tau (inline_body prog (ktr x))) := by
  rw [bind_trigger_vis]
  unfold inline_body
  rw [itreeS.unfold_iter]
  unfold handle_callE ITree.on_left itreeS.vis Vis
  change
    ITree.bind
      (ITree.bind
        (trigger (E := crisE.{g} «Σ») (F := crisE.{g} «Σ») X
          (subevent (E := pgE.{g}) (F := crisE.{g} «Σ») X ev))
        (fun v : X => Ret (E := crisE.{g} «Σ») (Sum.inl (ktr v))))
      (fun lr => ITree.on_left lr (fun l => Tau (ITree.iter (handle_callE prog) l))) =
    ITree.bind
      (trigger (E := pgE.{g}) (F := crisE.{g} «Σ») X ev)
      (fun x : X => Tau (ITree.iter (handle_callE prog) (ktr x)))
  rw [itreeS.bind_bind]
  apply congrArg
  funext x
  rw [itreeS.bind_ret_l]
  rfl

@[rocq_alias MIRed.ag]
theorem ag.{g,r} {«Σ» : GRA.{g+1}} {T : Type r} {X : Type (g+1)}
    (prog : String → fbody.{g} «Σ») (ev : agE.{g} «Σ» X)
    (ktr : X → itree (crisE.{g} «Σ») T) :
    inline_body prog
        (ITree.bind
          (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ») X ev)
          ktr) =
      ITree.bind
        (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ») X ev)
        (fun x : X => Tau (inline_body prog (ktr x))) := by
  rw [bind_trigger_vis]
  unfold inline_body
  rw [itreeS.unfold_iter]
  unfold handle_callE ITree.on_left itreeS.vis Vis
  change
    ITree.bind
      (ITree.bind
        (trigger (E := crisE.{g} «Σ») (F := crisE.{g} «Σ») X
          (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ») X ev))
        (fun v : X => Ret (E := crisE.{g} «Σ») (Sum.inl (ktr v))))
      (fun lr => ITree.on_left lr (fun l => Tau (ITree.iter (handle_callE prog) l))) =
    ITree.bind
      (trigger (E := agE.{g} «Σ») (F := crisE.{g} «Σ») X ev)
      (fun x : X => Tau (ITree.iter (handle_callE prog) (ktr x)))
  rw [itreeS.bind_bind]
  apply congrArg
  funext x
  rw [itreeS.bind_ret_l]
  rfl

@[rocq_alias MIRed.call]
theorem call.{g,r} {«Σ» : GRA.{g+1}} {T : Type r}
    (prog : String → fbody.{g} «Σ»)
    (ktr : Any.t.{g} → itree (crisE.{g} «Σ») T)
    (fn : String) (arg : Any.t.{g}) :
    inline_body prog
        (ITree.bind
          (trigger (E := callE.{g}) (F := crisE.{g} «Σ»)
            Any.t.{g} (callE.Call fn arg))
          ktr) =
      Tau (inline_body prog (ITree.bind (prog fn arg) (fun x : Any.t.{g} => Tau (ktr x)))) := by
  rw [bind_trigger_vis]
  unfold inline_body
  rw [itreeS.unfold_iter]
  unfold handle_callE ITree.on_left itreeS.vis Vis
  change
    ITree.bind
      (Ret (E := crisE.{g} «Σ»)
        (Sum.inl (ITree.bind (prog fn arg) (fun x : Any.t.{g} => Tau (ktr x)))))
      (fun lr => ITree.on_left lr (fun l => Tau (ITree.iter (handle_callE prog) l))) =
    Tau
      (ITree.iter (handle_callE prog)
        (ITree.bind (prog fn arg) (fun x : Any.t.{g} => Tau (ktr x))))
  rw [itreeS.bind_ret_l]
  rfl

private inductive inlineBindRel.{g,r,s} {«Σ» : GRA.{g+1}} {R : Type r} {T : Type s}
    (prog : String → fbody.{g} «Σ») :
    itree (crisE.{g} «Σ») T →
      itree (crisE.{g} «Σ») T → Prop where
  | refl (x : itree (crisE.{g} «Σ») T) : inlineBindRel prog x x
  | main (i : itree (crisE.{g} «Σ») R)
      (k : R → itree (crisE.{g} «Σ») T) :
      inlineBindRel prog
        (inline_body prog (ITree.bind i k))
        (ITree.bind (inline_body prog i) (fun x => inline_body prog (k x)))
  | tau (x y : itree (crisE.{g} «Σ») T)
      (rel : inlineBindRel (R := R) (T := T) prog x y) :
      inlineBindRel prog (Tau x) (Tau y)

private theorem inlineBindRel_trigger_case.{g,r,s} {«Σ» : GRA.{g+1}}
    {R : Type r} {T : Type s} {E : iEvent.{g}} [E -< crisE.{g} «Σ»]
    {X : Type (g+1)} (prog : String → fbody.{g} «Σ») (ev : E X)
    (kvis : X → itree (crisE.{g} «Σ») R)
    (k0 : R → itree (crisE.{g} «Σ») T) :
    ∃ a f f',
      PFunctor.M.dest
          (ITree.bind
            (trigger (E := E) (F := crisE.{g} «Σ») X ev)
            (fun x : X => Tau (inline_body prog (ITree.bind (kvis x) k0)))) =
        ⟨a, f⟩ ∧
      PFunctor.M.dest
          (ITree.bind
            (ITree.bind
              (trigger (E := E) (F := crisE.{g} «Σ») X ev)
              (fun x : X => Tau (inline_body prog (kvis x))))
            (fun r : R => inline_body prog (k0 r))) =
        ⟨a, f'⟩ ∧
      ∀ idx, inlineBindRel (R := R) (T := T) prog (f idx) (f' idx) := by
  rw [itreeS.bind_bind]
  rw [show (fun x : X =>
        ITree.bind
          (Tau (inline_body prog (kvis x)))
          (fun r : R => inline_body prog (k0 r))) =
      (fun x : X =>
        Tau
          (ITree.bind (inline_body prog (kvis x))
            (fun r : R => inline_body prog (k0 r)))) by
    funext x
    rw [itreeS.bind_tau]]
  rw [bind_trigger_vis (E := E) (F := crisE.{g} «Σ») ev
    (fun x : X => Tau (inline_body prog (ITree.bind (kvis x) k0)))]
  rw [bind_trigger_vis (E := E) (F := crisE.{g} «Σ») ev
    (fun x : X =>
      Tau
        (ITree.bind (inline_body prog (kvis x))
          (fun r : R => inline_body prog (k0 r))))]
  refine ⟨ITreeCore.Shape.vis X (subevent (E := E) (F := crisE.{g} «Σ») X ev),
    (fun x => Tau (inline_body prog (ITree.bind (kvis x) k0))),
    (fun x => Tau
      (ITree.bind (inline_body prog (kvis x))
        (fun r : R => inline_body prog (k0 r)))), ?_, ?_, ?_⟩
  · unfold vis Vis go
    rfl
  · unfold vis Vis go
    rfl
  · intro idx
    exact inlineBindRel.tau (R := R) (prog := prog) _ _
      (inlineBindRel.main (R := R) (T := T) (prog := prog) (kvis idx) k0)

@[rocq_alias MIRed.bind]
theorem bind.{g,r,s} {«Σ» : GRA.{g+1}} {R : Type r} {T : Type s}
    (prog : String → fbody.{g} «Σ»)
    (i : itree (crisE.{g} «Σ») R)
    (k : R → itree (crisE.{g} «Σ») T) :
    inline_body prog (ITree.bind i k) =
      ITree.bind (inline_body prog i) (fun x => inline_body prog (k x)) := by
  refine PFunctor.M.bisim (inlineBindRel (R := R) (T := T) prog) ?_ _ _
    (inlineBindRel.main (R := R) (T := T) (prog := prog) i k)
  intro x y hxy
  have same : ∀ z : itree (crisE.{g} «Σ») T,
      ∃ a fch gch, PFunctor.M.dest z = ⟨a, fch⟩ ∧
        PFunctor.M.dest z = ⟨a, gch⟩ ∧
          ∀ idx, inlineBindRel (R := R) (T := T) prog (fch idx) (gch idx) := by
    intro z
    rcases hdest : PFunctor.M.dest z with ⟨a, ch⟩
    exact ⟨a, ch, ch, rfl, rfl, fun idx =>
      inlineBindRel.refl (R := R) (prog := prog) (ch idx)⟩
  cases hxy with
  | refl _ =>
      exact same x
  | tau x y rel =>
      refine ⟨ITreeCore.Shape.tau, (fun _ => x), (fun _ => y), ?_, ?_, ?_⟩
      · unfold Tau go
        rfl
      · unfold Tau go
        rfl
      · intro idx
        cases idx
        exact rel
  | main i0 k0 =>
      cases hobs : observe i0 with
      | RetF r =>
          have hi : i0 = Ret r := by
            rw [itreeS.itree_eta i0, hobs]
            rfl
          rw [hi, itreeS.bind_ret_l, MIRed.ret, itreeS.bind_ret_l]
          exact same (inline_body prog (k0 r))
      | TauF t0 =>
          have hi : i0 = Tau t0 := by
            rw [itreeS.itree_eta i0, hobs]
            rfl
          rw [hi, itreeS.bind_tau, MIRed.tau, MIRed.tau,
            itreeS.bind_tau, itreeS.bind_tau]
          refine ⟨ITreeCore.Shape.tau,
            (fun _ => Tau (inline_body prog (ITree.bind t0 k0))),
            (fun _ => Tau
              (ITree.bind (inline_body prog t0)
                (fun x => inline_body prog (k0 x)))), ?_, ?_, ?_⟩
          · unfold Tau go
            rfl
          · unfold Tau go
            rfl
          · intro idx
            cases idx
            exact inlineBindRel.tau (R := R) (prog := prog) _ _
              (inlineBindRel.main (R := R) (T := T) (prog := prog) t0 k0)
      | VisF ev kvis =>
          have hi : i0 = Vis ev kvis := by
            rw [itreeS.itree_eta i0, hobs]
            rfl
          rw [hi, itreeS.bind_vis]
          cases ev with
          | inl1 ag =>
              rename_i X
              change ∃ a f f',
                PFunctor.M.dest
                  (inline_body prog
                    (vis (E := agE.{g} «Σ») (F := crisE.{g} «Σ») ag
                      (fun x => ITree.bind (kvis x) k0))) = ⟨a, f⟩ ∧
                PFunctor.M.dest
                    (ITree.bind
                      (inline_body prog
                        (vis (E := agE.{g} «Σ») (F := crisE.{g} «Σ») ag kvis))
                      (fun x : R => inline_body prog (k0 x))) = ⟨a, f'⟩ ∧
                  ∀ idx, inlineBindRel (R := R) (T := T) prog (f idx) (f' idx)
              rw [← (bind_trigger_vis (E := agE.{g} «Σ») (F := crisE.{g} «Σ») ag
                (fun x => ITree.bind (kvis x) k0))]
              rw [MIRed.ag (T := T) prog ag (fun x => ITree.bind (kvis x) k0)]
              rw [← (bind_trigger_vis (E := agE.{g} «Σ») (F := crisE.{g} «Σ») ag
                kvis)]
              rw [MIRed.ag (T := R) prog ag kvis]
              exact inlineBindRel_trigger_case (R := R) (T := T)
                (E := agE.{g} «Σ») prog ag kvis k0
          | inr1 rest =>
              cases rest with
              | inl1 c =>
                  cases c with
                  | Call fn args =>
                      change ∃ a f f',
                        PFunctor.M.dest
                          (inline_body prog
                            (vis (E := callE.{g}) (F := crisE.{g} «Σ»)
                              (callE.Call fn args)
                              (fun x => ITree.bind (kvis x) k0))) = ⟨a, f⟩ ∧
                        PFunctor.M.dest
                            (ITree.bind
                              (inline_body prog
                                (vis (E := callE.{g}) (F := crisE.{g} «Σ»)
                                  (callE.Call fn args) kvis))
                              (fun x : R => inline_body prog (k0 x))) = ⟨a, f'⟩ ∧
                          ∀ idx, inlineBindRel (R := R) (T := T) prog (f idx) (f' idx)
                      rw [← (bind_trigger_vis (E := callE.{g}) (F := crisE.{g} «Σ»)
                        (callE.Call fn args) (fun x => ITree.bind (kvis x) k0))]
                      rw [MIRed.call (T := T) prog (fun x => ITree.bind (kvis x) k0)
                        fn args]
                      rw [← (bind_trigger_vis (E := callE.{g}) (F := crisE.{g} «Σ»)
                        (callE.Call fn args) kvis)]
                      rw [MIRed.call (T := R) prog kvis fn args, itreeS.bind_tau]
                      let body : itree (crisE.{g} «Σ») R :=
                        ITree.bind (prog fn args) (fun x : Any.t.{g} => Tau (kvis x))
                      have hbody :
                          ITree.bind body k0 =
                            ITree.bind (prog fn args)
                              (fun x : Any.t.{g} => Tau (ITree.bind (kvis x) k0)) := by
                        unfold body
                        rw [itreeS.bind_bind]
                        apply congrArg
                        funext x
                        rw [itreeS.bind_tau]
                      rw [← hbody]
                      refine ⟨ITreeCore.Shape.tau,
                        (fun _ => inline_body prog (ITree.bind body k0)),
                        (fun _ =>
                          ITree.bind (inline_body prog body)
                            (fun r : R => inline_body prog (k0 r))), ?_, ?_, ?_⟩
                      · unfold Tau go
                        rfl
                      · unfold Tau go
                        rfl
                      · intro idx
                        cases idx
                        exact inlineBindRel.main (R := R) (T := T) (prog := prog) body k0
                  | Spawn fn args =>
                      change ∃ a f f',
                        PFunctor.M.dest
                          (inline_body prog
                            (vis (E := callE.{g}) (F := crisE.{g} «Σ»)
                              (callE.Spawn fn args)
                              (fun x => ITree.bind (kvis x) k0))) = ⟨a, f⟩ ∧
                        PFunctor.M.dest
                            (ITree.bind
                              (inline_body prog
                                (vis (E := callE.{g}) (F := crisE.{g} «Σ»)
                                  (callE.Spawn fn args) kvis))
                              (fun x : R => inline_body prog (k0 x))) = ⟨a, f'⟩ ∧
                          ∀ idx, inlineBindRel (R := R) (T := T) prog (f idx) (f' idx)
                      rw [← (bind_trigger_vis (E := callE.{g}) (F := crisE.{g} «Σ»)
                        (callE.Spawn fn args) (fun x => ITree.bind (kvis x) k0))]
                      rw [MIRed.spawn (T := T) prog fn args
                        (fun x => ITree.bind (kvis x) k0)]
                      rw [← (bind_trigger_vis (E := callE.{g}) (F := crisE.{g} «Σ»)
                        (callE.Spawn fn args) kvis)]
                      rw [MIRed.spawn (T := R) prog fn args kvis]
                      exact inlineBindRel_trigger_case (R := R) (T := T)
                        (E := callE.{g}) prog (callE.Spawn fn args) kvis k0
                  | Yield tid =>
                      change ∃ a f f',
                        PFunctor.M.dest
                          (inline_body prog
                            (vis (E := callE.{g}) (F := crisE.{g} «Σ»)
                              (callE.Yield tid)
                              (fun x => ITree.bind (kvis x) k0))) = ⟨a, f⟩ ∧
                        PFunctor.M.dest
                            (ITree.bind
                              (inline_body prog
                                (vis (E := callE.{g}) (F := crisE.{g} «Σ»)
                                  (callE.Yield tid) kvis))
                              (fun x : R => inline_body prog (k0 x))) = ⟨a, f'⟩ ∧
                          ∀ idx, inlineBindRel (R := R) (T := T) prog (f idx) (f' idx)
                      rw [← (bind_trigger_vis (E := callE.{g}) (F := crisE.{g} «Σ»)
                        (callE.Yield tid) (fun x => ITree.bind (kvis x) k0))]
                      rw [MIRed.yield (T := T) prog tid
                        (fun x => ITree.bind (kvis x) k0)]
                      rw [← (bind_trigger_vis (E := callE.{g}) (F := crisE.{g} «Σ»)
                        (callE.Yield tid) kvis)]
                      rw [MIRed.yield (T := R) prog tid kvis]
                      exact inlineBindRel_trigger_case (R := R) (T := T)
                        (E := callE.{g}) prog (callE.Yield tid) kvis k0
                  | GetTid =>
                      change ∃ a f f',
                        PFunctor.M.dest
                          (inline_body prog
                            (vis (E := callE.{g}) (F := crisE.{g} «Σ»)
                              callE.GetTid
                              (fun x => ITree.bind (kvis x) k0))) = ⟨a, f⟩ ∧
                        PFunctor.M.dest
                            (ITree.bind
                              (inline_body prog
                                (vis (E := callE.{g}) (F := crisE.{g} «Σ»)
                                  callE.GetTid kvis))
                              (fun x : R => inline_body prog (k0 x))) = ⟨a, f'⟩ ∧
                          ∀ idx, inlineBindRel (R := R) (T := T) prog (f idx) (f' idx)
                      rw [← (bind_trigger_vis (E := callE.{g}) (F := crisE.{g} «Σ»)
                        callE.GetTid (fun x => ITree.bind (kvis x) k0))]
                      rw [MIRed.gettid (T := T) prog (fun x => ITree.bind (kvis x) k0)]
                      rw [← (bind_trigger_vis (E := callE.{g}) (F := crisE.{g} «Σ»)
                        callE.GetTid kvis)]
                      rw [MIRed.gettid (T := R) prog kvis]
                      exact inlineBindRel_trigger_case (R := R) (T := T)
                        (E := callE.{g}) prog callE.GetTid kvis k0
              | inr1 rest =>
                  cases rest with
                  | inl1 pg =>
                      change ∃ a f f',
                        PFunctor.M.dest
                          (inline_body prog
                            (vis (E := pgE.{g}) (F := crisE.{g} «Σ») pg
                              (fun x => ITree.bind (kvis x) k0))) = ⟨a, f⟩ ∧
                        PFunctor.M.dest
                            (ITree.bind
                              (inline_body prog
                                (vis (E := pgE.{g}) (F := crisE.{g} «Σ») pg kvis))
                              (fun x : R => inline_body prog (k0 x))) = ⟨a, f'⟩ ∧
                          ∀ idx, inlineBindRel (R := R) (T := T) prog (f idx) (f' idx)
                      rw [← (bind_trigger_vis (E := pgE.{g}) (F := crisE.{g} «Σ») pg
                        (fun x => ITree.bind (kvis x) k0))]
                      rw [MIRed.pg (T := T) prog pg (fun x => ITree.bind (kvis x) k0)]
                      rw [← (bind_trigger_vis (E := pgE.{g}) (F := crisE.{g} «Σ») pg kvis)]
                      rw [MIRed.pg (T := R) prog pg kvis]
                      exact inlineBindRel_trigger_case (R := R) (T := T)
                        (E := pgE.{g}) prog pg kvis k0
                  | inr1 core =>
                      change ∃ a f f',
                        PFunctor.M.dest
                          (inline_body prog
                            (vis (E := coreE.{g}) (F := crisE.{g} «Σ») core
                              (fun x => ITree.bind (kvis x) k0))) = ⟨a, f⟩ ∧
                        PFunctor.M.dest
                            (ITree.bind
                              (inline_body prog
                                (vis (E := coreE.{g}) (F := crisE.{g} «Σ») core kvis))
                              (fun x : R => inline_body prog (k0 x))) = ⟨a, f'⟩ ∧
                          ∀ idx, inlineBindRel (R := R) (T := T) prog (f idx) (f' idx)
                      rw [← (bind_trigger_vis (E := coreE.{g}) (F := crisE.{g} «Σ») core
                        (fun x => ITree.bind (kvis x) k0))]
                      rw [MIRed.core (T := T) prog core (fun x => ITree.bind (kvis x) k0)]
                      rw [← (bind_trigger_vis (E := coreE.{g}) (F := crisE.{g} «Σ») core kvis)]
                      rw [MIRed.core (T := R) prog core kvis]
                      exact inlineBindRel_trigger_case (R := R) (T := T)
                        (E := coreE.{g}) prog core kvis k0

end MIRed


private theorem mInline_sandbox_impossibleU.{g,r} {«Σ» : GRA.{g+1}}
    (msk : emask.{g} «Σ») {R : Type r} :
    SB.sandbox msk (impossibleU (E := crisE.{g} «Σ») (A := R)) =
      impossibleU (E := crisE.{g} «Σ») (A := R) := by
  unfold impossibleU
  rw [bind_trigger_vis]
  unfold itreeS.vis
  rw [SBRed.vis]
  simp [SB.msk_default, subevent_core_cris_eq]
  congr
  funext v
  exact False.elim v.down.down

private theorem mInline_inline_take_false.{g,r} {«Σ» : GRA.{g+1}}
    (prog : String → fbody.{g} «Σ») {R : Type r} :
    inline_body prog
        (itreeS.vis (E := coreE.{g}) (F := crisE.{g} «Σ»)
          (coreE.Take (EventProp.{g} False))
          (fun v : EventProp.{g} False =>
            (False.elim v.down.down : itree (crisE.{g} «Σ») R))) =
      itreeS.vis (E := coreE.{g}) (F := crisE.{g} «Σ»)
        (coreE.Take (EventProp.{g} False))
        (fun v : EventProp.{g} False =>
          (False.elim v.down.down : itree (crisE.{g} «Σ») R)) := by
  rw [← (bind_trigger_vis (E := coreE.{g}) (F := crisE.{g} «Σ»)
    (coreE.Take (EventProp.{g} False))
    (fun v : EventProp.{g} False =>
      (False.elim v.down.down : itree (crisE.{g} «Σ») R)))]
  rw [MIRed.core (prog := prog) (ev := coreE.Take (EventProp.{g} False))]
  apply congrArg
  funext v
  exact False.elim v.down.down

private theorem mInline_sandbox_take_false.{g,r} {«Σ» : GRA.{g+1}}
    (msk : emask.{g} «Σ») {R : Type r} :
    SB.sandbox msk
        (itreeS.vis (E := coreE.{g}) (F := crisE.{g} «Σ»)
          (coreE.Take (EventProp.{g} False))
          (fun v : EventProp.{g} False =>
            (False.elim v.down.down : itree (crisE.{g} «Σ») R))) =
      itreeS.vis (E := coreE.{g}) (F := crisE.{g} «Σ»)
        (coreE.Take (EventProp.{g} False))
        (fun v : EventProp.{g} False =>
          (False.elim v.down.down : itree (crisE.{g} «Σ») R)) := by
  unfold itreeS.vis
  rw [SBRed.vis]
  simp [SB.msk_default, subevent_core_cris_eq]
  congr
  funext v
  exact False.elim v.down.down

private theorem mInline_inline_vis_ag.{g,r} {«Σ» : GRA.{g+1}} {X : Type (g+1)}
    {R : Type r} (prog : String → fbody.{g} «Σ») (ev : agE.{g} «Σ» X)
    (k : X → itree (crisE.{g} «Σ») R) :
    inline_body prog
        (Vis (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ») X ev) k) =
      Vis (subevent (E := agE.{g} «Σ») (F := crisE.{g} «Σ») X ev)
        (fun x => Tau (inline_body prog (k x))) := by
  change inline_body prog
      (itreeS.vis (E := agE.{g} «Σ») (F := crisE.{g} «Σ») ev k) =
    itreeS.vis (E := agE.{g} «Σ») (F := crisE.{g} «Σ») ev
      (fun x => Tau (inline_body prog (k x)))
  rw [← (bind_trigger_vis (E := agE.{g} «Σ») (F := crisE.{g} «Σ») ev k)]
  rw [MIRed.ag]
  exact bind_trigger_vis (E := agE.{g} «Σ») (F := crisE.{g} «Σ») ev
    (fun x => Tau (inline_body prog (k x)))

private theorem mInline_inline_vis_pg.{g,r} {«Σ» : GRA.{g+1}} {X : Type (g+1)}
    {R : Type r} (prog : String → fbody.{g} «Σ») (ev : pgE.{g} X)
    (k : X → itree (crisE.{g} «Σ») R) :
    inline_body prog
        (Vis (subevent (E := pgE.{g}) (F := crisE.{g} «Σ») X ev) k) =
      Vis (subevent (E := pgE.{g}) (F := crisE.{g} «Σ») X ev)
        (fun x => Tau (inline_body prog (k x))) := by
  change inline_body prog
      (itreeS.vis (E := pgE.{g}) (F := crisE.{g} «Σ») ev k) =
    itreeS.vis (E := pgE.{g}) (F := crisE.{g} «Σ») ev
      (fun x => Tau (inline_body prog (k x)))
  rw [← (bind_trigger_vis (E := pgE.{g}) (F := crisE.{g} «Σ») ev k)]
  rw [MIRed.pg]
  exact bind_trigger_vis (E := pgE.{g}) (F := crisE.{g} «Σ») ev
    (fun x => Tau (inline_body prog (k x)))

private theorem mInline_inline_vis_core.{g,r} {«Σ» : GRA.{g+1}} {X : Type (g+1)}
    {R : Type r} (prog : String → fbody.{g} «Σ») (ev : coreE.{g} X)
    (k : X → itree (crisE.{g} «Σ») R) :
    inline_body prog
        (Vis (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») X ev) k) =
      Vis (subevent (E := coreE.{g}) (F := crisE.{g} «Σ») X ev)
        (fun x => Tau (inline_body prog (k x))) := by
  change inline_body prog
      (itreeS.vis (E := coreE.{g}) (F := crisE.{g} «Σ») ev k) =
    itreeS.vis (E := coreE.{g}) (F := crisE.{g} «Σ») ev
      (fun x => Tau (inline_body prog (k x)))
  rw [← (bind_trigger_vis (E := coreE.{g}) (F := crisE.{g} «Σ») ev k)]
  rw [MIRed.core]
  exact bind_trigger_vis (E := coreE.{g}) (F := crisE.{g} «Σ») ev
    (fun x => Tau (inline_body prog (k x)))

private theorem mInline_inline_vis_spawn.{g,r} {«Σ» : GRA.{g+1}}
    {R : Type r} (prog : String → fbody.{g} «Σ») (fn : String) (args : Any.t.{g})
    (k : EventNat.{g} → itree (crisE.{g} «Σ») R) :
    inline_body prog
        (Vis (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} (callE.Spawn fn args)) k) =
      Vis (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} (callE.Spawn fn args))
        (fun x => Tau (inline_body prog (k x))) := by
  change inline_body prog
      (itreeS.vis (E := callE.{g}) (F := crisE.{g} «Σ») (callE.Spawn fn args) k) =
    itreeS.vis (E := callE.{g}) (F := crisE.{g} «Σ») (callE.Spawn fn args)
      (fun x => Tau (inline_body prog (k x)))
  rw [← (bind_trigger_vis (E := callE.{g}) (F := crisE.{g} «Σ»)
    (callE.Spawn fn args) k)]
  rw [MIRed.spawn]
  exact bind_trigger_vis (E := callE.{g}) (F := crisE.{g} «Σ»)
    (callE.Spawn fn args) (fun x => Tau (inline_body prog (k x)))

private theorem mInline_inline_vis_yield.{g,r} {«Σ» : GRA.{g+1}}
    {R : Type r} (prog : String → fbody.{g} «Σ») (tid : Nat)
    (k : EventUnit.{g} → itree (crisE.{g} «Σ») R) :
    inline_body prog
        (Vis (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventUnit.{g} (callE.Yield tid)) k) =
      Vis (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventUnit.{g} (callE.Yield tid))
        (fun x => Tau (inline_body prog (k x))) := by
  change inline_body prog
      (itreeS.vis (E := callE.{g}) (F := crisE.{g} «Σ») (callE.Yield tid) k) =
    itreeS.vis (E := callE.{g}) (F := crisE.{g} «Σ») (callE.Yield tid)
      (fun x => Tau (inline_body prog (k x)))
  rw [← (bind_trigger_vis (E := callE.{g}) (F := crisE.{g} «Σ»)
    (callE.Yield tid) k)]
  rw [MIRed.yield]
  exact bind_trigger_vis (E := callE.{g}) (F := crisE.{g} «Σ»)
    (callE.Yield tid) (fun x => Tau (inline_body prog (k x)))

private theorem mInline_inline_vis_gettid.{g,r} {«Σ» : GRA.{g+1}}
    {R : Type r} (prog : String → fbody.{g} «Σ»)
    (k : EventNat.{g} → itree (crisE.{g} «Σ») R) :
    inline_body prog
        (Vis (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} callE.GetTid) k) =
      Vis (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          EventNat.{g} callE.GetTid)
        (fun x => Tau (inline_body prog (k x))) := by
  change inline_body prog
      (itreeS.vis (E := callE.{g}) (F := crisE.{g} «Σ») callE.GetTid k) =
    itreeS.vis (E := callE.{g}) (F := crisE.{g} «Σ») callE.GetTid
      (fun x => Tau (inline_body prog (k x)))
  rw [← (bind_trigger_vis (E := callE.{g}) (F := crisE.{g} «Σ») callE.GetTid k)]
  rw [MIRed.gettid]
  exact bind_trigger_vis (E := callE.{g}) (F := crisE.{g} «Σ») callE.GetTid
    (fun x => Tau (inline_body prog (k x)))

private theorem mInline_inline_vis_call.{g,r} {«Σ» : GRA.{g+1}}
    {R : Type r} (prog : String → fbody.{g} «Σ») (fn : String) (args : Any.t.{g})
    (k : Any.t.{g} → itree (crisE.{g} «Σ») R) :
    inline_body prog
        (Vis (subevent (E := callE.{g}) (F := crisE.{g} «Σ»)
          Any.t.{g} (callE.Call fn args)) k) =
      Tau (inline_body prog
        (ITree.bind (prog fn args) (fun x : Any.t.{g} => Tau (k x)))) := by
  change inline_body prog
      (itreeS.vis (E := callE.{g}) (F := crisE.{g} «Σ») (callE.Call fn args) k) =
    Tau (inline_body prog (ITree.bind (prog fn args) (fun x : Any.t.{g} => Tau (k x))))
  rw [← (bind_trigger_vis (E := callE.{g}) (F := crisE.{g} «Σ»)
    (callE.Call fn args) k)]
  rw [MIRed.call]

private inductive sandboxInlineRel.{g} {«Σ» : GRA.{g+1}} (ms : Mod.t.{g} «Σ») :
    Citree.{g} (crisE.{g} «Σ») Any.t.{g} →
      Citree.{g} (crisE.{g} «Σ») Any.t.{g} → Prop where
  | refl (x : Citree.{g} (crisE.{g} «Σ») Any.t.{g}) :
      sandboxInlineRel ms x x
  | tau (x y : Citree.{g} (crisE.{g} «Σ») Any.t.{g})
      (rel : sandboxInlineRel ms x y) :
      sandboxInlineRel ms (Tau x) (Tau y)
  | main (msk : emask.{g} «Σ»)
      (itr : Citree.{g} (crisE.{g} «Σ») Any.t.{g})
      (IMG : img_msk msk)
      (SCP : msk_sub msk (msk_scp (Mod.scopes ms) msk_true)) :
      sandboxInlineRel ms
        (SB.sandbox (msk_scp (Mod.scopes ms) msk_true)
          (inline_body (sandboxed_prog ms) (SB.sandbox msk itr)))
        (inline_body (sandboxed_prog ms) (SB.sandbox msk itr))

private theorem mInline_vis_tau_step.{g} {«Σ» : GRA.{g+1}}
    (ms : Mod.t.{g} «Σ») (msk : emask.{g} «Σ»)
    {X : Type (g+1)} (ev : crisE.{g} «Σ» X)
    (k : X → Citree.{g} (crisE.{g} «Σ») Any.t.{g})
    (IMG : img_msk msk)
    (SCP : msk_sub msk (msk_scp (Mod.scopes ms) msk_true))
    (HINLINE :
      inline_body (sandboxed_prog ms)
          (Vis ev (fun x => SB.sandbox msk (k x))) =
        Vis ev (fun x => Tau (inline_body (sandboxed_prog ms) (SB.sandbox msk (k x)))))
    (HTOP :
      (msk_scp (Mod.scopes ms) msk_true) X ev = true ∨ SB.msk_default X ev = true) :
    ∃ a f f',
      PFunctor.M.dest
            (SB.sandbox (msk_scp (Mod.scopes ms) msk_true)
              (inline_body (sandboxed_prog ms)
                (Vis ev (fun x => SB.sandbox msk (k x))))) =
          ⟨a, f⟩ ∧
        PFunctor.M.dest
              (inline_body (sandboxed_prog ms)
                (Vis ev (fun x => SB.sandbox msk (k x)))) =
            ⟨a, f'⟩ ∧
          ∀ idx, sandboxInlineRel ms (f idx) (f' idx) := by
  have HTOP' :
      ((msk_scp (Mod.scopes ms) msk_true) X ev || SB.msk_default X ev) = true := by
    simpa only [Bool.or_eq_true] using HTOP
  rw [HINLINE]
  rw [SBRed.vis]
  simp [HTOP', SBRed.tau]
  refine ⟨ITreeCore.Shape.vis X ev,
    (fun x => Tau
      (SB.sandbox (msk_scp (Mod.scopes ms) msk_true)
        (inline_body (sandboxed_prog ms) (SB.sandbox msk (k x))))), ?_, ?_⟩
  · unfold Vis go
    rw [PFunctor.M.dest_mk]
    rfl
  · refine ⟨(fun x => Tau (inline_body (sandboxed_prog ms) (SB.sandbox msk (k x)))),
      ?_, ?_⟩
    · unfold Vis go
      rw [PFunctor.M.dest_mk]
      rfl
    · intro idx
      exact sandboxInlineRel.tau (ms := ms) _ _
        (sandboxInlineRel.main (ms := ms) msk (k idx) IMG SCP)

@[rocq_alias sandbox_inline_commute]
theorem sandbox_inline_commute.{g} {«Σ» : GRA.{g+1}}
    (ms : Mod.t.{g} «Σ») (msk : emask.{g} «Σ») (bd : fbody.{g} «Σ»)
    (arg : Any.t.{g})
    (IMG : img_msk msk)
    (SCP :
      (∀ (k : key) (v : Any.t.{g}),
        msk _ (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
          EventUnit.{g} (pgE.SPut k v)) = true →
        k.scope ∈ Mod.scopes ms) ∧
      (∀ (k : key),
        msk _ (subevent (E := pgE.{g}) (F := crisE.{g} «Σ»)
          Any.t.{g} (pgE.SGet k)) = true →
        k.scope ∈ Mod.scopes ms)) :
    SB.sandbox_body (inline_fsem ms (msk, bd)) arg =
      inline_body (sandboxed_prog ms) (SB.sandbox_body (msk, bd) arg) := by
  let top : emask.{g} «Σ» := msk_scp (Mod.scopes ms) msk_true
  have TOPIMG : img_msk top := by
    unfold top img_msk
    constructor
    · intro T
      rfl
    constructor
    · intro T
      rfl
    constructor
    · intro P
      rfl
    constructor
    · intro r
      rfl
    · intro P
      rfl
  have TOPSUB : msk_sub top top := by
    intro X ev h
    exact h
  have SCPIMPL0 : msk_sub msk top := by
    intro X ev hmsk
    unfold top
    cases ev with
    | inl1 ag =>
        cases ag <;> rfl
    | inr1 rest =>
        cases rest with
        | inl1 c =>
            cases c <;> rfl
        | inr1 rest =>
            cases rest with
            | inl1 pg =>
                cases pg with
                | SPut k v =>
                    unfold msk_scp
                    simp
                    exact (bool_decide_eq_true _).mpr (SCP.1 k v (by simpa using! hmsk))
                | SGet k =>
                    unfold msk_scp
                    simp
                    exact (bool_decide_eq_true _).mpr (SCP.2 k (by simpa using! hmsk))
            | inr1 core =>
                cases core <;> rfl
  have SCPIMPL : ∀ (fn : String) (msk0 : emask.{g} «Σ»)
      (bd0 : fbody.{g} «Σ»),
      PartialMap.get? (Mod.fnsems ms) (fname.funid fn) = some (some (msk0, bd0)) →
      msk_sub msk0 top := by
    intro fn msk0 bd0 hlookup
    have hlookup_omap :
        PartialMap.get? (omap_id (Mod.fnsems ms)) (fname.funid fn) =
          some (msk0, bd0) := by
      rw [lookup_omap_id, hlookup]
      rfl
    have hscope := Mod.well_scoped_fns ms (fname.funid fn) (msk0, bd0) hlookup_omap
    intro X ev hmsk
    unfold top
    cases ev with
    | inl1 ag =>
        cases ag <;> rfl
    | inr1 rest =>
        cases rest with
        | inl1 c =>
            cases c <;> rfl
        | inr1 rest =>
            cases rest with
            | inl1 pg =>
                cases pg with
                | SPut k v =>
                    unfold msk_scp
                    simp
                    exact (bool_decide_eq_true _).mpr (hscope.1 k v (by simpa using! hmsk))
                | SGet k =>
                    unfold msk_scp
                    simp
                    exact (bool_decide_eq_true _).mpr (hscope.2 k (by simpa using! hmsk))
            | inr1 core =>
                cases core <;> rfl
  unfold inline_fsem SB.sandbox_body
  dsimp
  refine PFunctor.M.bisim (sandboxInlineRel.{g} ms) ?_ _ _
    (sandboxInlineRel.main (ms := ms) msk (bd arg) IMG SCPIMPL0)
  intro x y hxy
  have same : ∀ z : Citree.{g} (crisE.{g} «Σ») Any.t.{g},
      ∃ a fch gch, PFunctor.M.dest z = ⟨a, fch⟩ ∧
        PFunctor.M.dest z = ⟨a, gch⟩ ∧
          ∀ idx, sandboxInlineRel.{g} ms (fch idx) (gch idx) := by
    intro z
    rcases hdest : PFunctor.M.dest z with ⟨a, ch⟩
    exact ⟨a, ch, ch, rfl, rfl, fun idx => sandboxInlineRel.refl (ms := ms) (ch idx)⟩
  cases hxy with
  | refl z =>
      exact same x
  | tau x y rel =>
      refine ⟨ITreeCore.Shape.tau, (fun _ => x), (fun _ => y), ?_, ?_, ?_⟩
      · unfold Tau go
        rw [PFunctor.M.dest_mk]
        rfl
      · unfold Tau go
        rw [PFunctor.M.dest_mk]
        rfl
      · intro idx
        cases idx
        exact rel
  | main msk0 itr IMG0 SCP0 =>
      cases hobs : observe itr with
      | RetF r =>
          have hitr : itr = Ret r := by
            rw [itreeS.itree_eta itr, hobs]
            rfl
          rw [hitr, SBRed.ret, MIRed.ret, SBRed.ret]
          exact same (Ret r)
      | TauF itr' =>
          have hitr : itr = Tau itr' := by
            rw [itreeS.itree_eta itr, hobs]
            rfl
          rw [hitr, SBRed.tau, MIRed.tau, SBRed.tau, SBRed.tau]
          refine ⟨ITreeCore.Shape.tau,
            (fun _ => Tau
              (SB.sandbox top
                (inline_body (sandboxed_prog ms) (SB.sandbox msk0 itr')))),
            (fun _ => Tau
              (inline_body (sandboxed_prog ms) (SB.sandbox msk0 itr'))), ?_, ?_, ?_⟩
          · unfold top Tau go
            rw [PFunctor.M.dest_mk]
            rfl
          · unfold Tau go
            rw [PFunctor.M.dest_mk]
            rfl
          · intro idx
            cases idx
            exact sandboxInlineRel.tau (ms := ms) _ _
              (sandboxInlineRel.main (ms := ms) msk0 itr' IMG0 SCP0)
      | VisF ev kvis =>
          have hitr : itr = Vis ev kvis := by
            rw [itreeS.itree_eta itr, hobs]
            rfl
          rw [hitr, SBRed.vis]
          by_cases hallow : msk0 _ ev = true ∨ SB.msk_default _ ev = true
          · have hallow' : (msk0 _ ev || SB.msk_default _ ev) = true := by
              simpa only [Bool.or_eq_true] using hallow
            simp [hallow']
            have htop : top _ ev = true ∨ SB.msk_default _ ev = true := by
              cases hallow with
              | inl hmsk => exact Or.inl (SCP0 _ ev hmsk)
              | inr hdefault => exact Or.inr hdefault
            cases ev with
            | inl1 ag =>
                simpa [top] using! mInline_vis_tau_step (ms := ms) msk0
                  (sum1.inl1 ag) kvis IMG0 SCP0
                  (mInline_inline_vis_ag (prog := sandboxed_prog ms) ag
                    (fun x => SB.sandbox msk0 (kvis x)))
                  htop
            | inr1 rest =>
                cases rest with
                | inl1 c =>
                    cases c with
                    | Call fn args =>
                        have hcall :
                            inline_body (sandboxed_prog ms)
                              (Vis (sum1.inr1 (sum1.inl1 (callE.Call fn args)))
                                (fun x => SB.sandbox msk0 (kvis x))) =
                              Tau (inline_body (sandboxed_prog ms)
                                (ITree.bind (sandboxed_prog ms fn args)
                                  (fun x : Any.t.{g} => Tau (SB.sandbox msk0 (kvis x))))) := by
                          simpa using! mInline_inline_vis_call (prog := sandboxed_prog ms)
                            fn args (fun x => SB.sandbox msk0 (kvis x))
                        rw [hcall, SBRed.tau]
                        let T : Citree.{g} (crisE.{g} «Σ») Any.t.{g} :=
                          ITree.bind (sandboxed_prog ms fn args)
                            (fun x : Any.t.{g} => Tau (SB.sandbox msk0 (kvis x)))
                        have hT : SB.sandbox top T = T := by
                          subst T
                          have himp :
                              SB.sandbox top
                                  (impossibleU (E := crisE.{g} «Σ») (A := Any.t.{g})) =
                                impossibleU (E := crisE.{g} «Σ») (A := Any.t.{g}) :=
                            mInline_sandbox_impossibleU top
                          unfold sandboxed_prog
                          rw [SBRed.bind]
                          cases hfind : PartialMap.get? (Mod.fnsems ms) (fname.funid fn) with
                          | none =>
                              rw [lookup_omap_id, hfind]
                              simp [unwrapU, impossibleU_bind]
                              rw [himp, impossibleU_bind]
                          | some opt =>
                              cases opt with
                              | none =>
                                  rw [lookup_omap_id, hfind]
                                  simp [unwrapU, impossibleU_bind]
                                  rw [himp, impossibleU_bind]
                              | some kb =>
                                  rcases kb with ⟨msk1, bd0⟩
                                  rw [lookup_omap_id, hfind]
                                  simp [unwrapU, itreeS.bind_ret_l]
                                  unfold SB.sandbox_body
                                  dsimp
                                  rw [sandbox_sandbox (t := bd0 args) (msk1 := msk1)
                                    (msk2 := top) (SCPIMPL fn msk1 bd0 hfind)]
                                  apply congrArg
                                  funext x
                                  rw [SBRed.tau]
                                  rw [sandbox_sandbox (t := kvis x) (msk1 := msk0)
                                    (msk2 := top) SCP0]
                        refine ⟨ITreeCore.Shape.tau,
                          (fun _ => SB.sandbox top (inline_body (sandboxed_prog ms) T)),
                          ?_, ?_⟩
                        · unfold Tau go
                          rw [PFunctor.M.dest_mk]
                          rfl
                        · refine ⟨(fun _ => inline_body (sandboxed_prog ms) T), ?_, ?_⟩
                          · unfold Tau go
                            rw [PFunctor.M.dest_mk]
                            rfl
                          · intro idx
                            cases idx
                            have rel := sandboxInlineRel.main (ms := ms) top T TOPIMG TOPSUB
                            rw [hT] at rel
                            exact rel
                    | Spawn fn args =>
                        simpa [top] using! mInline_vis_tau_step (ms := ms) msk0
                          (sum1.inr1 (sum1.inl1 (callE.Spawn fn args))) kvis IMG0 SCP0
                          (mInline_inline_vis_spawn (prog := sandboxed_prog ms) fn args
                            (fun x => SB.sandbox msk0 (kvis x)))
                          htop
                    | Yield tid =>
                        simpa [top] using! mInline_vis_tau_step (ms := ms) msk0
                          (sum1.inr1 (sum1.inl1 (callE.Yield tid))) kvis IMG0 SCP0
                          (mInline_inline_vis_yield (prog := sandboxed_prog ms) tid
                            (fun x => SB.sandbox msk0 (kvis x)))
                          htop
                    | GetTid =>
                        simpa [top] using! mInline_vis_tau_step (ms := ms) msk0
                          (sum1.inr1 (sum1.inl1 callE.GetTid)) kvis IMG0 SCP0
                          (mInline_inline_vis_gettid (prog := sandboxed_prog ms)
                            (fun x => SB.sandbox msk0 (kvis x)))
                          htop
                | inr1 rest =>
                    cases rest with
                    | inl1 pg =>
                        simpa [top] using! mInline_vis_tau_step (ms := ms) msk0
                          (sum1.inr1 (sum1.inr1 (sum1.inl1 pg))) kvis IMG0 SCP0
                          (mInline_inline_vis_pg (prog := sandboxed_prog ms) pg
                            (fun x => SB.sandbox msk0 (kvis x)))
                          htop
                    | inr1 core =>
                        simpa [top] using! mInline_vis_tau_step (ms := ms) msk0
                          (sum1.inr1 (sum1.inr1 (sum1.inr1 core))) kvis IMG0 SCP0
                          (mInline_inline_vis_core (prog := sandboxed_prog ms) core
                            (fun x => SB.sandbox msk0 (kvis x)))
                          htop
          · have hallow' : (msk0 _ ev || SB.msk_default _ ev) = false := by
              apply Bool.eq_false_iff.mpr
              intro htrue
              apply hallow
              simpa only [Bool.or_eq_true] using htrue
            simp [hallow']
            rw [mInline_inline_take_false (sandboxed_prog ms)]
            rw [mInline_sandbox_take_false]
            simpa using! same
              (itreeS.vis (E := coreE.{g}) (F := crisE.{g} «Σ»)
                (coreE.Take (EventProp.{g} False))
                (fun v : EventProp.{g} False =>
                  (False.elim v.down.down :
                    Citree.{g} (crisE.{g} «Σ») Any.t.{g})))

end

end CRIS
