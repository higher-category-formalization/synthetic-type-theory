import FlatParameters.CocartAssignment
import FlatParameters.Universality

namespace RSTT.FlatParameters.Cocart
open TT Products Transpose LICS.Mode
set_option maxRecDepth 38000
set_option maxHeartbeats 8400000
variable {Γ : Env} {a b e x y z p h f u : Expr} {i j k : Nat}

open Categories (maps names namesTyped)
open Space (base baseTyped)
def uniqueName (x h : Expr) := SubtypeTest.nameProof x h Realization.labels
theorem uniqueNameTyped (hx : Judges Γ x U) (hh : Judges Γ h (base x)) :
    Judges Γ (uniqueName x h) (Test.prop (names x h)) :=
  SubtypeTest.uniqueName hx hh (Realization.labelsTyped Γ)
def left (x h : Expr) := FlatFiber.right (maps x) (Categories.forget x) h
def right (x h : Expr) := FlatFiber.right (displayed x) (forget x) h
def uniqueLeft (x h : Expr) :=
  Test.pull 1 1 (left x h)
    (FlatFiber.asInverse 1 1 (maps x) (base x) (Categories.forget x) h)
    (Test.flatProof (names x h) (uniqueName x h))
def uniqueRight (x h : Expr) :=
  Test.pull 1 1 (right x h) (Equiv.symm 1 1 (left x h) (right x h) (square x h)) (uniqueLeft x h)

section
variable (hx : Judges (Γ.lock flat) x U) (hh : Judges (Γ.lock flat) h (base x))
include hx hh
theorem uniqueLeftTyped : Judges Γ (uniqueLeft x h) (Test.prop (left x h)) :=
  Test.pullTyped (FlatFiber.rightTyped (Categories.mapsTyped hx) (baseTyped hx) (Categories.forgetTyped hx) hh)
    (.flat (namesTyped hx hh))
    (FlatFiber.asInverseTyped (Categories.mapsTyped hx) (baseTyped hx) (Categories.forgetTyped hx) hh)
    (Test.flatProp (namesTyped hx hh) (uniqueNameTyped hx hh))
theorem uniqueRightTyped : Judges Γ (uniqueRight x h) (Test.prop (right x h)) := by
  have a := FlatFiber.rightTyped (Categories.mapsTyped hx) (baseTyped hx) (Categories.forgetTyped hx) hh
  have b := FlatFiber.rightTyped (displayedTyped hx) (baseTyped hx) (forgetTyped hx) hh
  exact Test.pullTyped b a (Equiv.symmTyped a b (squareTyped hx hh)) (uniqueLeftTyped hx hh)
end

def canonical (x : Expr) := Expr.one .mapFlat (assign x)
def certificate (x : Expr) :=
  Specified.apply 1 (.one .flat (maps x)) (.one .flat (displayed x)) (.one .flat (base x))
    (.one .mapFlat (Categories.forget x)) (.one .mapFlat (forget x)) (canonical x)
    (FlatPi.lam (base x) (uniqueLeft (x.wk 0) (.var 0)))
    (FlatPi.lam (base x) (uniqueRight (x.wk 0) (.var 0)))
    (FlatPi.lam (base x) (square (x.wk 0) (.var 0)))
    (Specified.triangleTerm (maps x) (Categories.forget x))

theorem canonicalTyped (hx : Judges (Γ.lock flat) x U) :
    Judges Γ (certificate x) (invertible (.one .flat (maps x)) (.one .flat (displayed x)) (canonical x)) := by
  have a := Categories.mapsTyped hx
  have b := displayedTyped hx
  have c := baseTyped hx
  have m := Categories.forgetTyped hx
  have g := forgetTyped hx
  have k := assignTyped hx
  have w : Judges ((Γ.snoc flat (base x)).lock flat) (.var 0) (base (x.wk 0)) := by
    rw [← Space.wk_base]
    exact Judges.top (bottom _)
  have l := hx.wkLock (base x) flat
  refine Specified.applyTyped (.flat a) (.flat b) (.flat c) (.mapFlat m) (.mapFlat g)
    (.mapFlat k) (Descent.embedding a c m ?_) (Descent.embedding b c g ?_)
    (Descent.allTyped a b c m g ?_) (Specified.triangleTyped a c m g k ?_)
  · rw [Categories.wk_maps,Categories.wk_forget]; exact uniqueLeftTyped l w
  · rw [wkDisplayed,wkForget]; exact uniqueRightTyped l w
  · rw [Categories.wk_maps,wkDisplayed,Categories.wk_forget,wkForget]; exact squareTyped l w
  · rw [wkForget,wkAssign,Categories.wk_forget]; exact assignBeta _ _

def result (x : Expr) :=
  Expr.pack (equivType (.one .flat (maps x)) (.one .flat (displayed x))) (canonical x) (certificate x)
theorem specified (hx : Judges (Γ.lock flat) x U) :
    Judges Γ (result x) (equivType (.one .flat (maps x)) (.one .flat (displayed x))) :=
  packEquiv (.flat (Categories.mapsTyped hx)) (.flat (displayedTyped hx)) (.mapFlat (assignTyped hx))
    (canonicalTyped hx)

def allBases := FlatPi.lam U (result (.var 0))
theorem allBasesTyped (Γ : Env) : Judges Γ allBases statement := by
  have h := Space.topBase Γ
  exact FlatPi.lamTyped (.typeU _) (equivTyped (.flat (Categories.mapsTyped h)) (.flat (displayedTyped h)))
    (specified h)

end RSTT.FlatParameters.Cocart
