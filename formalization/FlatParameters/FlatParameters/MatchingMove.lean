import FlatParameters.MatchingMaps
import FlatParameters.MatchingPaths
import FlatParameters.MatchingPoint

/-! Keep corner composition abstract during comparison of the two squares. -/

namespace RSTT.FlatParameters.Derivation.Matching
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

open ShortEdges (Frame setup applyFrame)

def transportArgs (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun c => k c fun y => k c fun x => k c fun z =>
    k (eq x y) fun p => k (eq x z) (body c y x z p)
def transportType := transportArgs all fun _ y _ z _ _ => eq y z
def transportBody := transportArgs lam fun c y x z p q =>
  chain 0 c y x z (back 0 c x y p) q
theorem transportChecked : Every .empty (transportBody 0) (transportType 0) :=
  validate (by unfold accepts; decide +kernel)
def moving (k : Form) (d : Frame) (h a f t p : Form) :=
  six k (app a d.b) (app (destination d t h) d.b) (app (d.first t) d.b)
    (app f d.b) (common d h t) p
def restrictFixed (k : Form) (d : Frame) (h a f : Form) := lam (standard d a f) fun z =>
  pair (pointed d a f) (destination d (fst z) h)
    (moving k d h a f (fst z) (ap (endpoint d a) (snd z)))
def restrictTags (k : Form) (d : Frame) (h a f : Form) := lam (tagged d a f) fun z =>
  pair (pointed d a f) (destination d (fst z) h)
    (moving k d h a f (fst z) (app (snd z) d.b))
def fixedWith (k : Form) (d : Frame) (h a f : Form) :=
  isEquiv (standard d a f) (pointed d a f) (restrictFixed k d h a f)
def middleWith (k : Form) (d : Frame) (h a f : Form) :=
  isEquiv (tagged d a f) (pointed d a f) (restrictTags k d h a f)

end RSTT.FlatParameters.Derivation.Matching
