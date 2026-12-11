/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Library.Helping.HelpingOnOffproofCorrect

@[expose] public section

/-! # Helping on/off proof layer

This module preserves the original `CRIS.Library.Helping.HelpingOnOffproof` import surface.
The proof of `helping_onoff_correct` is split by Coq proof phase into:

* `HelpingOnOffproofBase`: pre-theorem definitions and reusable local facts;
* `HelpingOnOffproofInitial`: named helpers for the initial coinduction branches;
* `HelpingOnOffproofContinue`: reusable Paco invariant continuation lemmas;
* `HelpingOnOffproofCases`: ordinary return and done-client case lemmas;
* `HelpingOnOffproofPending`: Coq line 1359 pending-client chunk;
* `HelpingOnOffproofInProgress`: Coq line 1526 self-job chunk;
* `HelpingOnOffproofBeingHelped`: Coq line 1526 being-helped chunk;
* `HelpingOnOffproofHelperThread`: Coq line 1774 helper-thread chunk;
* `HelpingOnOffproofContext`: Coq line 2078 ordinary context-event chunk;
* `HelpingOnOffproofCall*`: Coq line 2447 call chunk and its subcases;
* `HelpingOnOffproofInnerSpawn`: Coq line 3348 inner-spawn continuation;
* `HelpingOnOffproofJoin`: Coq line 3420 join continuation;
* `HelpingOnOffproofTerminate`: Coq line 3519 termination continuation;
* `HelpingOnOffproofCorrect`: the exported theorem and remaining coinduction body.
-/

namespace CRIS

namespace HelpingOnOff

end HelpingOnOff

end CRIS
