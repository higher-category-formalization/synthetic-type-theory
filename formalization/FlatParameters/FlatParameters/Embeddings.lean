import FlatParameters.Specified
import FlatParameters.SpaceDescent

/-! The two projections to the type of flat families are embeddings. -/
namespace RSTT.FlatParameters
open TT LICS.Mode
variable {Γ : Env} {a b c f g t x h : Expr} {i : Nat}

namespace Descent

def modalProp (a f : Expr) := Test.prop
  (fiber (.one .flat (a.wk 0)) (.one .mapFlat (f.wk 0)) (.var 0))

theorem introProp (a f : Expr) :
    branch (modalProp a f) = Test.prop (FlatFiber.right (a.wk 0) (f.wk 0) (.var 0)) := by
  have d (w : Expr) : sub boxTop (w.wk 0) = w.wk 0 := branch_wk w
  simp only [branch, modalProp, Test.sub_prop, sub_fiber, sub, d]; rfl

theorem embedding (ha : Judges (Γ.lock flat) a (.univ i))
    (hc : Judges (Γ.lock flat) c (.univ i)) (hf : Judges (Γ.lock flat) f (a.fn c))
    (ht : Judges (Γ.snoc flat c) t (Test.prop (FlatFiber.right (a.wk 0) (f.wk 0) (.var 0)))) :
    Judges Γ (FlatPi.lam c t)
      (Specified.embedding (.one .flat a) (.one .flat c) (.one .mapFlat f)) := by
  apply onPoints (b:=modalProp a f) (j:=i) hc
  · have l := Test.propTyped (fiberTyped ((Judges.flat ha).wk (.one .flat c))
      ((Judges.flat hc).wk (.one .flat c)) ((Judges.mapFlat hf).wkFn (.one .flat c)) .here)
    rw [Nat.max_self] at l
    exact l
  · rw [introProp]; exact ht

theorem allTyped (ha : Judges (Γ.lock flat) a (.univ i))
    (hb : Judges (Γ.lock flat) b (.univ i)) (hc : Judges (Γ.lock flat) c (.univ i))
    (hf : Judges (Γ.lock flat) f (a.fn c)) (hg : Judges (Γ.lock flat) g (b.fn c))
    (ht : Judges (Γ.snoc flat c) t
      (equivType (FlatFiber.right (a.wk 0) (f.wk 0) (.var 0))
        (FlatFiber.right (b.wk 0) (g.wk 0) (.var 0)))) :
    Judges Γ (FlatPi.lam c t) (all (.one .flat a) (.one .flat b) (.one .flat c)
      (.one .mapFlat f) (.one .mapFlat g)) := by
  apply onPoints (b:=flatPoint a b f g) (j:=i) hc
  · have l := fiberTyped ((Judges.flat ha).wk (.one .flat c))
      ((Judges.flat hc).wk (.one .flat c)) ((Judges.mapFlat hf).wkFn (.one .flat c)) .here
    have r := fiberTyped ((Judges.flat hb).wk (.one .flat c))
      ((Judges.flat hc).wk (.one .flat c)) ((Judges.mapFlat hg).wkFn (.one .flat c)) .here
    have e := equivTyped l r
    simp only [Nat.max_self] at e
    exact e
  · rw [onBox]; exact ht


end Descent
namespace Space
set_option maxRecDepth 8000
set_option maxHeartbeats 900000

def firstProp (x h : Expr) :=
  Test.pull 1 1 (FlatFiber.right (maps x) (forget x) h)
    (FlatFiber.asInverse 1 1 (maps x) (base x) (forget x) h)
    (Test.flatProof (names x h) (uniqueName x h))
def secondProp (x h : Expr) :=
  let a := FlatFiber.right (maps x) (forget x) h
  let b := FlatFiber.right (families x) (underlying x) h
  Test.pull 1 1 b (Equiv.symm 1 1 a b (square x h)) (firstProp x h)

section
variable (hx : Judges (Γ.lock flat) x (.univ 1)) (hh : Judges (Γ.lock flat) h (base x))
include hx hh

theorem firstPropTyped :
    Judges Γ (firstProp x h) (Test.prop (FlatFiber.right (maps x) (forget x) h)) :=
  Test.pullTyped (FlatFiber.rightTyped (mapsTyped hx) (baseTyped hx) (forgetTyped hx) hh)
    (.flat (namesTyped hx hh))
    (FlatFiber.asInverseTyped (mapsTyped hx) (baseTyped hx) (forgetTyped hx) hh)
    (Test.flatProp (namesTyped hx hh) (uniqueNameTyped hx hh))

theorem secondPropTyped :
    Judges Γ (secondProp x h) (Test.prop (FlatFiber.right (families x) (underlying x) h)) := by
  have a := FlatFiber.rightTyped (mapsTyped hx) (baseTyped hx) (forgetTyped hx) hh
  have b := FlatFiber.rightTyped (familiesTyped hx) (baseTyped hx) (underlyingTyped hx) hh
  exact Test.pullTyped b a (Equiv.symmTyped a b (squareTyped hx hh)) (firstPropTyped hx hh)

end

end Space
end RSTT.FlatParameters
