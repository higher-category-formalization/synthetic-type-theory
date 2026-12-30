import FlatParameters.PropUniverse
import FlatParameters.FlatProduct

/-! Package the comparison as one internal modal product over the name,
using the ordinary Π and flat elimination presentation in LICS §2.1. -/
namespace RSTT.FlatParameters.HProp
open TT LICS.Mode Transpose
variable {Γ : Env} {x y f g h z : Expr} {i j k l : Nat}

def atName (n : Nat) (x f g : Expr) :=
  comparisonType n (x.wk 0) (f.wk 0) (g.wk 0) (.var 0)

def allNames (n : Nat) (x y f g : Expr) := FlatPi.pi (x.fn y) (atName n x f g)

def abstractNames (i n : Nat) (x y f : Expr) :=
  FlatPi.lam (x.fn y) (smallComparison i n (x.wk 0) (y.wk 0) (f.wk 0) (.var 0))

theorem sub_allNames (s : Sub) (n : Nat) (x y f g : Expr) :
    sub s (allNames n x y f g) =
      allNames n (sub s x) (sub s y) (sub s f) (sub s g) := by
  simp only [allNames,FlatPi.sub_pi,sub_fn,atName,sub_comparisonType,sub_wk]; rfl

theorem sub_abstractNames (s : Sub) (i n : Nat) (x y f : Expr) :
    sub s (abstractNames i n x y f) =
      abstractNames i n (sub s x) (sub s y) (sub s f) := by
  simp only [abstractNames,FlatPi.sub_lam,sub_fn,sub_smallComparison,sub_wk]; rfl

theorem nameBeta (i n : Nat) (x y f h : Expr) :
    Conv (FlatPi.app (abstractNames i n x y f) h) (smallComparison i n x y f h) := by
  apply Conv.trans (FlatPi.beta _ _ _)
  rw [← sub_replace, sub_smallComparison]
  simp only [sub_replace, Expr.sub_wk]
  exact .refl _

theorem top (Γ : Env) (x y : Expr) :
    Judges ((Γ.snoc flat (x.fn y)).lock flat) (.var 0) ((x.wk 0).fn (y.wk 0)) := by
  rw [← wk_fn]
  exact Judges.top (bottom _)

theorem locked (n : Nat) (hf : Judges (Γ.lock flat) f ((cubes n y).fn (code i))) (w : Expr) :
    Judges ((Γ.snoc flat w).lock flat) (f.wk 0) ((cubes n (y.wk 0)).fn (code i)) := by
  have t := hf.lockFn w flat
  rw [wk_code, wk_subst (cubes _ _), sub_cubes, ← wk_subst] at t
  exact t

section
variable (hx : Judges (Γ.lock flat) x (.univ k)) (hy : Judges (Γ.lock flat) y (.univ l))
include hx

theorem atNameTyped (n : Nat) (hf : Judges (Γ.lock flat) f ((cubes n y).fn (code i)))
    (hg : Judges (Γ.lock flat) g (y.fn (code j))) :
    Judges (Γ.snoc flat (x.fn y)) (atName n x f g) (.univ (max (max k j) (max k i))) :=
  comparisonTypeTyped n (hx.wkLock (x.fn y) flat) (locked n hf (x.fn y))
    (locked 0 hg (x.fn y)) (top Γ x y)

theorem specialize (n : Nat) (hf : Judges (Γ.lock flat) f ((cubes n y).fn (code i)))
    (hg : Judges (Γ.lock flat) g (y.fn (code j))) (hz : Judges Γ z (allNames n x y f g))
    (hh : Judges (Γ.lock flat) h (x.fn y)) :
    Judges Γ (FlatPi.app z h) (comparisonType n x f g h) := by
  have t := FlatPi.appTyped (atNameTyped hx n hf hg) hz hh
  rw [← sub_replace,atName,sub_comparisonType] at t
  simp only [sub_replace,Expr.sub_wk] at t
  exact t

include hy
theorem allNamesTyped (n : Nat) (hf : Judges (Γ.lock flat) f ((cubes n y).fn (code i)))
    (hg : Judges (Γ.lock flat) g (y.fn (code j))) :
    Judges Γ (allNames n x y f g)
      (.univ (max (max k l) (max (max k j) (max k i)))) :=
  FlatPi.piTyped (hx.fn hy) (atNameTyped hx n hf hg)
end

theorem abstractNamesTyped (n : Nat) (hx : Judges (Γ.lock flat) x (.univ (i+1)))
    (hy : Judges (Γ.lock flat) y (.univ (i+1)))
    (hf : Judges (Γ.lock flat) f ((cubes n y).fn (code i))) :
    Judges Γ (abstractNames i n x y f) (allNames n x y f (small i n y f)) := by
  let a := x.fn y
  refine FlatPi.lamTyped (hx.fn hy) (atNameTyped hx n hf (smallTyped n hy hf)) ?_
  rw [atName, wk_subst (small _ _ _ _),sub_small,← wk_subst,← wk_subst]
  exact smallComparisonTyped n (hx.wkLock a flat) (hy.wkLock a flat)
    (locked n hf a) (top Γ x y)

/-- The output name is independent of the parameter space X.
The second object term quantifies over all flat names X → Uᵢ. -/
theorem lemma10 (n : Nat) (hx : Judges (Γ.lock flat) x (.univ (i+1)))
    (hf : Judges (Γ.lock flat) f ((cubes n (.univ i)).fn (code i))) :
    Judges (Γ.lock flat) (small i n (.univ i) f) ((Expr.univ i).fn (code (level i n))) ∧
    Judges Γ (abstractNames i n x (.univ i) f)
      (allNames n x (.univ i) f (small i n (.univ i) f)) :=
  ⟨smallTyped n (.typeU i) hf, abstractNamesTyped n hx (.typeU i) hf⟩

end RSTT.FlatParameters.HProp
