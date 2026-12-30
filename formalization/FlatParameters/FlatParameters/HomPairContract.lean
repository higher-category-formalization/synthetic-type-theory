import FlatParameters.Recognition
import FlatParameters.Products

/-! Paths of endpoint pairs via a contractible total space.
The two endpoint paths remain independent. -/
namespace RSTT.FlatParameters.Derivation.HomEndpoints
open TT
set_option maxRecDepth 30000
set_option maxHeartbeats 1050000
namespace Paths
open Script

def value (x a b : Script) := pair (prod x x) a b
def separate (a b c d : Script) := prod (path a c) (path b d)
def together (x a b c d : Script) := path (value x a b) (value x c d)
def codes (x a b : Script) := lam (prod x x) fun z => separate a b (fst z) (snd z)
def base (a b : Script) := pair (separate a b a b) (refl a) (refl b)
def bundle (x a b : Script) := sig (prod x x) (app (codes x a b))
def center (x a b : Script) := pair (bundle x a b) (value x a b) (base a b)
def atProof (x a b c d p q : Script) :=
  path (center x a b)
    (pair (bundle x a b) (value x c d) (pair (separate a b c d) p q))
def radial (x a b c p : Script) :=
  piT x fun d => piT (path b d) (atProof x a b c d p)
def reach (i : Nat) (x a b c d p q : Script) :=
  let u := lam x fun z => lam (path b z) fun r =>
    elim i x b (lam x fun y => lam (path b y) (atProof x a b a y (refl a)))
      (refl (center x a b)) z r
  let k := elim i x a (lam x fun z => lam (path a z) (radial x a b z)) u c p
  app (app (asT k (radial x a b c p)) d) q

def closeAt (x a b y v : Script) :=
  path (center x a b) (pair (bundle x a b) y v)
def atPoint (x a b y : Script) :=
  piT (app (codes x a b) y) (closeAt x a b y)
def radialType (i : Nat) := piT (U i) fun x => piT x fun a => piT x fun b =>
  piT x fun c => piT (path a c) (radial x a b c)
def radialBody (i : Nat) := lam (U i) fun x => lam x fun a => lam x fun b =>
  lam x fun c => lam (path a c) fun p => lam x fun d => lam (path b d) (reach i x a b c d p)
theorem radialChecked : Every .empty (radialBody 0).read (radialType 0).read :=
  verified (t:=radialBody 0) (a:=radialType 0) 60 (by unfold derivable; decide +kernel)


end Paths
end RSTT.FlatParameters.Derivation.HomEndpoints
