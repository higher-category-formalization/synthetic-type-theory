import FlatParameters.FactorDiagonal
import FlatParameters.LocalTriangles

/-! The local arrow type over a line remembers its initial point. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Factor.Start
open Script Sorting Selection

def object (s q : Script) := sig s (app q)
def first (s p q : Script) := lam (object s q) fun z => app p (fst z)
def forget (s p q x : Script) := lam (tagged s p q x) fun z =>
  pair (object s q) (fst z) (snd (snd z))
def sectionAt (s a p q w : Script) := lam a fun x => app (forget s p q x) (app w x)
def point (s a p q w z : Script) :=
  path (app (sectionAt s a p q w) (app (first s p q) z)) z
def pointType (n : Nat) := entry n piT fun s a p q _ w =>
  piT s fun f => piT (app q f) fun h => point s a p q w (pair (object s q) f h)
def display (n : Nat) := entry n lam fun s _ p q u w =>
  lam s fun f => lam (app q f) fun h =>
    let x := app p f
    let v := asTag s p q x f (refl x) h
    ap (forget s p q x) (bin (app u x) (app w x) v)
theorem displayTyped : Every .empty (display 0).read (pointType 0).read :=
  verified (t := display 0) (a := pointType 0) 80 (by unfold derivable; decide +kernel)

def unitType (n : Nat) := entry n piT fun s a p q _ w =>
  triangles (object s q) (sectionAt s a p q w) (first s p q)
def unitBody (n : Nat) := lam LocalFamilies.repTarget fun repack => lam (pointType n) fun k =>
  entry n lam fun s a p q u w =>
    let t := object s q
    lam t fun z =>
      let y := pair t (fst z) (snd z)
      let x := app (sectionAt s a p q w) (app (first s p q) z)
      let law := bin (bin (bin k s a) p q) u w
      joinPath n t x y z (bin law (fst z) (snd z)) (app (bin repack s q) z)
def unitArgs (n : Nat) := arr LocalFamilies.repTarget (arr (pointType n) (unitType n))
theorem unitBodyTyped : Every .empty (unitBody 0).read (unitArgs 0).read :=
  verified (t := unitBody 0) (a := unitArgs 0) 80 (by unfold derivable; decide +kernel)


def unit := bin (unitBody 0) LocalFamilies.repTerm (display 0)
theorem unitTyped : Every .empty unit.read (unitType 0).read :=
  (unitBodyTyped.app LocalFamilies.repChecked).app displayTyped
end Factor.Start
end RSTT.FlatParameters.Derivation
