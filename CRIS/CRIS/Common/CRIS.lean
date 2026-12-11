module

public import CRIS.Common.Common
public import CRIS.Common.ConcRA

/-! # `CRIS` library re-exports (CRIS port)

Lean port of `theories/common/CRIS.v`.  In Coq this file just `Export`s the
top-level CRIS development.  Modules that depend on `itree`/`paco`
(`FSpec`, `Sp`, `Fn`, `SMod`, `Mod`, `ISim*`, `WSim*`, `CallFilter`,
`SysFilter`, `Tactics*`, `IrisTactics`, `CtxRefine*`, `ClosedAdequacy`,
`MainAdequacy`) are deferred until those libraries are ported. -/
