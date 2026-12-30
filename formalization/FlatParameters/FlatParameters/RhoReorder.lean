import FlatParameters.RhoTwoEdges

/-! Reorder the data of two displayed edges and their common-vertex path. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

namespace Outer

def codeAtPoint (x a i j p u v : Script) :=
  path (Derivation.transport 0 x a i u j p) v
def line (i a f : Script) := Actual.sec i a f
def rightAt (i b x a f g p s : Script) := sig (line i a g) fun t =>
  codeAtPoint x a (app f b) (app g b) p (app s b) (app t b)
def compatible (i b x a f g p : Script) := sig (line i a f) (rightAt i b x a f g p)
def overEdgePair (i b x a h : Script) :=
  compatible i b x a (fst h) (fst (snd h)) (snd (snd h))
def displayedHorn (i b x a : Script) := sig (shared i b x) (overEdgePair i b x a)
def remaining (i b x f : Script) := sig (arr i x) fun g => bin (based i b x) f g
def latter (i b x a v : Script) := sig (Actual.displayed i x a) fun w =>
  levels i b x a v w
def group (i b x a f s g t p e : Script) :=
  let h := pair (shared i b x) f (pair (remaining i b x f) g p)
  let z := pair (compatible i b x a f g p) s (pair (rightAt i b x a f g p s) t e)
  pair (displayedHorn i b x a) h z
def ungroup (i b x a f s g t p e : Script) :=
  let u := pair (Actual.displayed i x a) f s
  let v := pair (Actual.displayed i x a) g t
  let z := pair (pathCode x a (app f b) (app g b) (app s b) (app t b)) p e
  pair (arranged i b x a) u (pair (latter i b x a u) v z)
def gather (i b x a : Script) := lam (arranged i b x a) fun z =>
  let u := fst z
  let v := fst (snd z)
  let r := snd (snd z)
  group i b x a (fst u) (snd u) (fst v) (snd v) (fst r) (snd r)
def release (i b x a : Script) := lam (displayedHorn i b x a) fun z =>
  let h := fst z
  let u := snd z
  ungroup i b x a (fst h) (fst u) (fst (snd h)) (fst (snd u)) (snd (snd h)) (snd (snd u))

end Outer
end RSTT.FlatParameters.Derivation.Promotion.Rho
