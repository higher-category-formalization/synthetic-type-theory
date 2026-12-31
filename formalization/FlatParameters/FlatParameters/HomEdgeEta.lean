import FlatParameters.HomDifference

/-! Eta for a path with its two endpoint witnesses, expressed using
the dependent pair eliminator. -/
namespace RSTT.FlatParameters.Derivation.HomLocality
open TT Script
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 3000
namespace Edge

def triple (s p q : Script) := sig s fun x => prod (app p x) (app q x)
def formed (s p q x u v : Script) :=
  pair (triple s p q) x (pair (prod (app p x) (app q x)) u v)
def expanded (s p q z : Script) := formed s p q (fst z) (fst (snd z)) (snd (snd z))
def original (s p q z : Script) := path (expanded s p q z) z
def repackType (n : Nat) := piT (U n) fun s => piT (arr s (U n)) fun p =>
  piT (arr s (U n)) fun q => piT (triple s p q) (original s p q)
def repack (n : Nat) := lam (U n) fun s => lam (arr s (U n)) fun p =>
  lam (arr s (U n)) fun q =>
  let d := triple s p q
  let k := lam s fun x =>
    let b := prod (app p x) (app q x)
    lam b fun w => split w (lam b fun y => original s p q (pair d x y))
      (lam (app p x) fun u => lam (app q x) fun v => refl (formed s p q x u v))
  lam d fun z => split z (lam d (original s p q)) k
theorem repackChecked : Every .empty (repack 0).read (repackType 0).read :=
  verified (t:=repack 0) (a:=repackType 0) 65 (by unfold derivable; decide +kernel)

end Edge
end RSTT.FlatParameters.Derivation.HomLocality
