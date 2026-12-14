module
public import ClightPlus.ProgramProof.ClightPlusModuleInterface
@[expose] public section
namespace ClightPlus.ModuleTemplate
open CRIS Iris BI Iris.Std Iris.ProofMode
noncomputable section
variable {«Σ» : GRA.{1}} [clightmemGS «Σ»]

/-- Select one initialized global; its block follows from its current environment index. -/
theorem permissions_at (publics : List String) (ge defs : GEnv.t.{0})
    (n : Nat) (entry : String × Any.t.{0}) (b : block)
    (LOOKUP : defs[n]? = some entry) :
    genv_permissions («Σ» := «Σ») publics ge defs b ⊢
      genv_permissions publics ge [entry] ((Pos.succ^[n]) b) := by
  induction n generalizing defs b with
  | zero =>
    rw [show (Pos.succ^[0]) b = b from rfl]
    cases defs with
    | nil => cases LOOKUP
    | cons hd tl =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at LOOKUP
      subst entry
      rcases hd with ⟨name, gd⟩
      cases E : Any.downcast (T := globdef Clight.fundef Ctypes.type) gd with
      | none => simp [genv_permissions, E]
      | some defn =>
        cases defn <;> simp only [Function.iterate_zero_apply, genv_permissions, E]
        all_goals
          iintro ⟨H, _⟩
          isplitl [H]
          · iexact H
          · iemp_intro
  | succ n ih =>
    cases defs with
    | nil => cases LOOKUP
    | cons hd tl =>
      rcases hd with ⟨name, gd⟩
      simp only [List.getElem?_cons_succ] at LOOKUP
      rw [show (Pos.succ^[n + 1]) b = (Pos.succ^[n]) (Pos.succ b) from rfl]
      cases E : Any.downcast (T := globdef Clight.fundef Ctypes.type) gd with
      | none =>
        simp only [genv_permissions, E]
        iintro %H
        exact H.elim
      | some defn =>
        have NEXT := ih tl (Pos.succ b) LOOKUP
        simp only [genv_permissions] at NEXT
        cases defn <;> simp only [genv_permissions, E] <;>
          (iintro ⟨_, H⟩; iapply NEXT; iexact H)

/-- A module contract can identify a global by name and definition, leaving its
address existential until assembly supplies the linked environment. -/
def GlobalResource (env : Environment) (name : String)
    (gd : globdef Clight.fundef Ctypes.type) : iProp «Σ» :=
  iprop(∃ n : Nat, ⌜env.genv[n]? = some (name, (gd↑ : Any.t.{0}))⌝ ∗
    genv_permissions env.publics env.genv [(name, (gd↑ : Any.t.{0}))]
      ((Pos.succ^[n]) Pos.P1))

theorem global_resource (env : Environment) (name : String)
    (gd : globdef Clight.fundef Ctypes.type)
    (LOOKUP : ∃ n : Nat, env.genv[n]? = some (name, (gd↑ : Any.t.{0}))) :
    genv_permissions («Σ» := «Σ») env.publics env.genv env.genv Pos.P1 ⊢
      GlobalResource env name gd := by
  obtain ⟨n, LOOKUP⟩ := LOOKUP
  iintro H
  iunfold GlobalResource
  iexists n
  isplitl []
  · ipure_intro; exact LOOKUP
  · iapply permissions_at env.publics env.genv env.genv n _ Pos.P1 LOOKUP
    iexact H
end
end ClightPlus.ModuleTemplate
