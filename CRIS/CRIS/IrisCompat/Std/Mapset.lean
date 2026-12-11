module

public import CRIS.IrisCompat.Std.GMap
public import Iris.Std.GenSetsInstances

/-! Map-backed set compatibility. -/

@[expose] public section

namespace Iris.Std

abbrev Mapset (K : Type u) [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K] :=
  Std.ExtTreeSet K compare

abbrev mapset := Mapset

abbrev GSet := Mapset

abbrev gset := GSet

end Iris.Std
