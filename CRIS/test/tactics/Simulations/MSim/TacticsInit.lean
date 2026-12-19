module

import CRIS.Simulations.MSim.Test.TacticsInit

namespace CRIS.Test.TacticsInit

-- The full direct, framed, and common-module cases live in Test.TacticsInit.
-- A bare proposition fits neither constructor and must not be accepted.
example : True := by
  fail_if_success cStartModSim
  fail_if_success cStartModSim (fun _ => True)
  fail_if_success cStartFunSim
  trivial

end CRIS.Test.TacticsInit
