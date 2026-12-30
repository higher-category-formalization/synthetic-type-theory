import FlatParameters.PropCode
import FlatParameters.TestMixed
import FlatParameters.MixedInputs
import FlatParameters.UniformSections

/-! Reading the type field of HProp in both section spaces. Pairing
with a proof changes neither endpoint up to computational conversion. -/
namespace RSTT.FlatParameters.HProp
open TT LICS.Mode Transpose
variable {Γ : Env} {x y h f p c g e : Expr} {i j k l n : Nat}

def sectionType (x f h : Expr) :=
  Expr.bind .pi x (.one .fst (Display.sectionBody f h))

def comparisonType (n : Nat) (x f g h : Expr) :=
  equivType (.one .flat (sectionType x g h))
    (.one .flat (sectionType (cubes n x) f (act n x h)))

theorem sub_sectionType (s : Sub) (x f h : Expr) :
    sub s (sectionType x f h) = sectionType (sub s x) (sub s f) (sub s h) := by
  simp only [sectionType,Display.sectionBody,Display.eval,sub,sub_wk]; rfl

theorem sub_comparisonType (s : Sub) (n : Nat) (x f g h : Expr) :
    sub s (comparisonType n x f g h) =
      comparisonType n (sub s x) (sub s f) (sub s g) (sub s h) := by
  simp only [comparisonType,sub_equivType,sub,sub_sectionType,sub_cubes,sub_act]

theorem sectionTypeTyped (hx : Judges Γ x (.univ k)) (hf : Judges Γ f (y.fn (code i)))
    (hh : Judges Γ h (x.fn y)) : Judges Γ (sectionType x f h) (.univ (max k i)) :=
  .pi hx (.fst ((wkFn hf x).applyFn ((hh.wkFn x).applyFn .here)))

theorem comparisonTypeTyped (n : Nat) (hx : Judges (Γ.lock flat) x (.univ k))
    (hf : Judges (Γ.lock flat) f ((cubes n y).fn (code i)))
    (hg : Judges (Γ.lock flat) g (y.fn (code j))) (hh : Judges (Γ.lock flat) h (x.fn y)) :
    Judges Γ (comparisonType n x f g h) (.univ (max (max k j) (max k i))) :=
  equivTyped (.flat (sectionTypeTyped hx hg hh))
    (.flat (sectionTypeTyped (cubesTyped n hx) hf (actTyped n hx hh)))

theorem sectionValues (x y f h : Expr) :
    Conv (Display.sections x (values y f) h) (sectionType x f h) := by
  refine .bind (.refl _) ?_
  rw [Display.sectionBody,wk_values]
  exact valuesBeta _ _ _

theorem sectionCombine (i : Nat) (x y p c h : Expr) :
    Conv (Display.sections x p h) (sectionType x (combine i y p c) h) := by
  refine .bind (.refl _) ?_
  simp only [Display.sectionBody,wk_combine]
  exact (combineBeta _ _ _ _ _).symm

theorem via (n : Nat) (hx : Judges (Γ.lock flat) x (.univ k))
    (hy : Judges (Γ.lock flat) y (.univ l))
    (hf : Judges (Γ.lock flat) f ((cubes n y).fn (code i)))
    (hh : Judges (Γ.lock flat) h (x.fn y))
    (hp : Judges (Γ.lock flat) p (y.fn (.univ j)))
    (hc : Judges (Γ.lock flat) c (Test.pointwise y p))
    (he : Judges Γ e (equivType (.one .flat (Display.sections x p h))
      (.one .flat (tested n x (values (cubes n y) f) h)))) :
    Judges Γ e (comparisonType n x f (combine j y p c) h) :=
  he.conv (comparisonTypeTyped n hx hf (combineTyped hy hp hc) hh)
    (equivCongr (.one (sectionCombine _ _ _ _ _ _)) (.one (sectionValues _ _ _ _)))

end RSTT.FlatParameters.HProp
