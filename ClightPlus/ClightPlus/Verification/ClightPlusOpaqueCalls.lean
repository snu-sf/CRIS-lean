module
public import ClightPlus.Verification.ClightPlusCall
public import ClightPlus.ProofMode.ClightPlusMemTactics
@[expose] public section
namespace ClightPlus
open CRIS itreeS Lean Iris.ProofMode

/-- Apply the proved Hoare-call protocol without unfolding it at each call site. -/
macro "cOpaqueCallS " arg:term " with " "[" hs:ident* "]"
    " as " "(" ret:rcasesPat ")" post:ident ist:ident : tactic => do
  let pi ← `(Iris.ProofMode.icasesPatAlts| $post:ident)
  let ii ← `(Iris.ProofMode.icasesPatAlts| $ist:ident)
  `(tactic| (
    try simp only [SRed.bind, SBRed.bind, itreeS.bind_bind]
    try rw [ClightCall.sandbox_hoare_call (IMG := by clScoped) (CALL := by clScoped)]
    iapply wsim_hoare_call_simple_src (meta_arg := $arg) (SPEC := by rfl)
    isplitl [$hs*]
    rotate_left
    isplitl [$ist]
    iexact $ist:ident
    iintro %$ret ⟨$pi, $ii⟩
    rotate_right
  ))

/-- Lean adapters retain the dynamic postcondition; destruct it with ordinary Iris patterns. -/
macro "cOpaqueLoad " arg:term " with " "[" hs:ident* "]"
    " as " "(" ret:rcasesPat ")" post:ident ist:ident : tactic =>
  `(tactic| cOpaqueCallS $arg with [$hs*] as ($ret) $post $ist)

macro "cOpaqueStore " arg:term " with " "[" hs:ident* "]"
    " as " "(" ret:rcasesPat ")" post:ident ist:ident : tactic =>
  `(tactic| cOpaqueCallS $arg with [$hs*] as ($ret) $post $ist)
end ClightPlus
