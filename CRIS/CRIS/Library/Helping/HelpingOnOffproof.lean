/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffproofBase
public import CRIS.Library.Helping.HelpingOnOffproofCorrect

@[expose] public section

/-! # Helping erasure

The coinduction in `HelpingOnOffproofCorrect` uses the invariant from
`HelpingOnOffBase`. The scheduler selects an owner, a helper or an ordinary
thread. The corresponding proofs live in `HelpingOnOffOwner`, `HelpingOnOffHelper`
and `HelpingOnOffOrdinary`, following the split in `library/helping/HelpingOnOffproof.v`.
-/
