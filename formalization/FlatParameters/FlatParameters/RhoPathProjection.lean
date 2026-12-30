import FlatParameters.RhoTotalHorn

/-! Literal outgoing horns, their projections, and dependent witnesses at the common vertex. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Outer.Ordinary

def pairCode (n : Nat) (x a y z e : Form) :=
  let code := PairPaths.code x a (fst y) (fst z) (snd y) (snd z)
  app (lam code id) (TT.Induction.carry n (PairPaths.total x a)
    (PairPaths.motive x a (fst y) (snd y)) y (PairPaths.root x a (fst y) (snd y)) z e)
def literalHorn (i b x : Form) :=
  Form.sum (arr i x) fun f => Form.sum (arr i x) fun g => eq (app f b) (app g b)
def raw (i b x a : Form) := literalHorn i b (PairPaths.total x a)
def basePath (n : Nat) (x a y z e : Form) :=
  eq (fst (pairCode n x a y z e)) (ap (PairPaths.project x a) e)
def pathType (n : Nat) := all (U n) fun x => all (arr x (U 0)) fun a =>
  let s := PairPaths.total x a
  all s fun y => all s fun z => all (eq y z) (basePath n x a y z)
def pathProof (n : Nat) := lam (U n) fun x => lam (arr x (U 0)) fun a =>
  let s := PairPaths.total x a
  lam s fun y => lam s fun z => lam (eq y z) fun e =>
    induction n s y (lam s fun w => lam (eq y w) (basePath n x a y w))
      (refl (refl (fst y))) z e
theorem pathChecked0 : Every .empty (pathProof 0 0) (pathType 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem pathChecked1 : Every .empty (pathProof 1 0) (pathType 1 0) :=
  validate (by unfold accepts; decide +kernel)

def bases (i b x : Form) := Pullback.horn i b x
def total (i b x a : Form) := Family.sumSpace (bases i b x) (Pullback.family i b x a)
def first (i f : Form) := lam i fun j => fst (app f j)
def second (i f : Form) := lam i fun j => snd (app f j)
def presented (i b x f g p : Form) :=
  let l := Pullback.startAt i b x
  record (arr i x) (arr i x) l l f g p
def above (i b x a f g p s t e : Form) :=
  record (Pullback.sectionsAt i a f) (Pullback.sectionsAt i a g)
    (Pullback.moveAt i b x a f g p) (Pullback.finalAt i b a g) s t e
def basePair (i b x w p : Form) :=
  presented i b x (first i (fst w)) (first i (fst (snd w))) p
def atCorner (n : Nat) (b x a w : Form) :=
  pairCode n x a (app (fst w) b) (app (fst (snd w)) b) (snd (snd w))
def decompose (n : Nat) (i b x a : Form) := lam (raw i b x a) fun w =>
  let f := fst w
  let g := fst (snd w)
  let code := PairPaths.code x a (fst (app f b)) (fst (app g b)) (snd (app f b)) (snd (app g b))
  app (lam code fun p =>
    pair (total i b x a) (basePair i b x w (fst p))
      (above i b x a (first i f) (first i g) (fst p) (second i f) (second i g) (snd p)))
    (atCorner n b x a w)

end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
