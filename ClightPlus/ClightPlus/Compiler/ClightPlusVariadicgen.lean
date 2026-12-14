/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.Compiler.ClightPlusgen

@[expose] public section

/-! Compatibility names for the primary compiler, which now uses variadic function bodies. -/

namespace ClightPlus.Variadic

noncomputable section

variable {«Σ» : CRIS.GRA.{1}}

abbrev get_fnsems_mode := ClightPlus.get_fnsems_mode («Σ» := «Σ»)

abbrev compile_mode := ClightPlus.compile_mode («Σ» := «Σ»)

end
end ClightPlus.Variadic
