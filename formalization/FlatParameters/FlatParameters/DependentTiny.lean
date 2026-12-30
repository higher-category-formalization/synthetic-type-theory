import FlatParameters.ApplySections

/-! The dependent transpose for a map of arbitrary witness spaces
over the interval power. The base point is η after the supplied name. -/
namespace RSTT.FlatParameters.Transpose
open TT LICS.Mode
variable {Γ : Env} {x y d f h : Expr} {i : Nat}

def upperLifts (x y d f h : Expr) :=
  lifts x (.one .repr d) (onMaps d y.power f) (after x (unitAt y) h)
def lowerLifts (x d f h : Expr) :=
  lifts x.power d f (powMap x h)

def lifted (i : Nat) (x y d f h : Expr) :=
  sections i i i i i x y d f h (upperLifts x y d f h) (lowerLifts x d f h)
    (atParameters i x (.one .repr d) (.one .repr y.power) (onMaps d y.power f)
      (after x (unitAt y) h))
    (atParameters i x.power d y.power f (powMap x h))

section
variable (hd : Judges (Γ.lock flat) d (.univ i)) (hy : Judges (Γ.lock flat) y (.univ i))
    (hf : Judges (Γ.lock flat) f (d.fn y.power)) (hx : Judges (Γ.lock flat) x (.univ i))
    (hh : Judges (Γ.lock flat) h (x.fn y))
include hd hy hf hx hh

theorem upperLiftsTyped :
    Judges (Γ.lock flat) (upperLifts x y d f h) (.univ i) := by
  have r := liftsTyped hx (.reprT hd.again) (.reprT hy.power.again)
    (mapsTyped hd.again hy.power.again hf.again) (hx.after (unitTyped hy.again) hh)
  simp only [Nat.max_self] at r
  exact r

theorem lowerLiftsTyped :
    Judges (Γ.lock flat) (lowerLifts x d f h) (.univ i) := by
  have r := liftsTyped hx.power hd hy.power hf (powerAction hx hh)
  simp only [Nat.max_self] at r
  exact r

theorem liftedTyped :
    Judges Γ (lifted i x y d f h)
      (equivType (.one .flat (upperLifts x y d f h)) (.one .flat (lowerLifts x d f h))) :=
  sectionsTyped hd hy hf hx hh (upperLiftsTyped hd hy hf hx hh) (lowerLiftsTyped hd hy hf hx hh)
    (atParametersTyped hx (.reprT hd.again) (.reprT hy.power.again)
      (mapsTyped hd.again hy.power.again hf.again) (hx.after (unitTyped hy.again) hh))
    (atParametersTyped hx.power hd hy.power hf (powerAction hx hh))
end
end RSTT.FlatParameters.Transpose
