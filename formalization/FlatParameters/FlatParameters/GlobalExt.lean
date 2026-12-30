import FlatParameters.UnaryPower
import FlatParameters.MixedExt
import FlatParameters.Contractions
import FlatParameters.Zip
import FlatParameters.TrianglePath

/-! Dependent function extensionality from a small base to a large family via a contractible extra coordinate. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 30000
set_option maxHeartbeats 7400000

namespace GlobalChoice
open Script Sorting
open SmallPower (apply5 thick)

def big (x p : Script) := piT (thick x) fun z => app p (fst z)
def little (x p : Script) := piT x (app p)
def extendTo (x _p f : Script) := lam (thick x) fun z => app f (fst z)
def shrink (x p : Script) := lam (big x p) fun w => lam x fun a =>
  app w (pair (thick x) a (root (U 0) x))

def extUp := lam (extType 1) fun ext => lam (U 0) fun x => lam (arr x (U 1)) fun p =>
  let d := little x p
  lam d fun f => lam d fun g => lam (hom x f g) fun h =>
    let u := extendTo x p f
    let v := extendTo x p g
    let k := shrink x p
    let a := apply5 ext (thick x) (lam (thick x) fun z => app p (fst z))
      u v (lam (thick x) fun z => app h (fst z))
    let b := joinPath 1 d (app k u) (app k v) g (ap k a) (eta g)
    joinPath 1 d f (app k u) g (reversePath 1 d (app k u) f (eta f)) b
def extUpType := arr (extType 1) (extTypeAt 0 1)

def propPi (i j : Nat) := piT (U i) fun x => piT (arr x (U j)) fun p =>
  arr (piT x fun a => isProp (app p a)) (isProp (little x p))
def propTerm (i j : Nat) := lam (extTypeAt i j) fun ext =>
  lam (U i) fun x => lam (arr x (U j)) fun p =>
  lam (piT x fun a => isProp (app p a)) fun h =>
  lam (little x p) fun f => lam (little x p) fun g =>
    apply5 ext x p f g (lam x fun a => bin (app h a) (app f a) (app g a))

def propType (i j : Nat) := arr (extTypeAt i j) (propPi i j)

theorem extUpChecked : Every .empty extUp.read extUpType.read :=
  verified (t:=extUp) (a:=extUpType) 80 (by unfold derivable; decide +kernel)
theorem propDownChecked : Every .empty (propTerm 1 0).read (propType 1 0).read :=
  verified (t:=propTerm 1 0) (a:=propType 1 0) 80 (by unfold derivable; decide +kernel)
theorem propSameChecked : Every .empty (propTerm 0 0).read (propType 0 0).read :=
  verified (t:=propTerm 0 0) (a:=propType 0 0) 80 (by unfold derivable; decide +kernel)

def enlarge := Expr.two .app extUp.read (shift 1 extProof.read)
def lower := Expr.two .app (propTerm 1 0).read (Mixed.ext 0)
def keep (i : Nat) := Expr.two .app (propTerm i i).read (shift i extProof.read)
theorem enlargeTyped (Γ : Env) : Judges Γ enlarge (extTypeAt 0 1).read :=
  (extUpChecked.closed 0 Γ).app (functionExtensionality Γ 1)
theorem lowerTyped (Γ : Env) : Judges Γ lower (propPi 1 0).read :=
  (propDownChecked.closed 0 Γ).app (Mixed.extTyped Γ 0)
theorem keepTyped (Γ : Env) (i : Nat) : Judges Γ (keep i) (propPi i i).read :=
  (propSameChecked.closed i Γ).app (functionExtensionality Γ i)

end GlobalChoice
end RSTT.FlatParameters.Derivation
