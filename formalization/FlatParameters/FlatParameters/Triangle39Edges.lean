import FlatParameters.Triangle39Shape

/-! The bottom, right and diagonal restrictions follow from one retraction path. Applying the family to the base paths identifies the three restrictions of its extension. -/
namespace RSTT.FlatParameters.Derivation.Triangle39
open TT
open RelativeGluing (Product sub_Product productTyped)
open Triangle (I shape first second shapeTyped)
set_option maxRecDepth 32000
set_option maxHeartbeats 3400000
set_option pp.maxSteps 1500
variable {Γ : Env} {x u a b i j z t p : Expr}
def edge01 := TT.edge01 0
def edge12 := TT.edge12 0
def edge02 := TT.diagonal 0
def lo := Expr.basic .lo
def hi := Expr.basic .hi
theorem edge01Typed (Γ : Env) : Judges Γ edge01 (I.fn shape) :=
  closed (TT.checked 70 rfl) Γ
theorem edge12Typed (Γ : Env) : Judges Γ edge12 (I.fn shape) :=
  closed (TT.checked 70 rfl) Γ
theorem edge02Typed (Γ : Env) : Judges Γ edge02 (I.fn shape) :=
  closed (TT.checked 70 rfl) Γ

def over (x u : Expr) := Expr.bind .lam shape (point (x.wk 0) (u.wk 0) (.var 0))
theorem overBeta (x u t : Expr) : Conv (.two .app (over x u) t) (point x u t) := by
  refine .trans .beta ?_
  rw [← sub_replace,sub_point,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk]
  exact .refl _
theorem overTyped (hx : Judges Γ x (.univ 1)) (hu : Judges Γ u x) :
    Judges Γ (over x u) (shape.fn (base x)) := by
  rw [Expr.fn,wkBase]
  exact .lam (shapeTyped Γ) (pointTyped (hx.wk _) (hu.wk _) .here)

theorem coordinatePath (hi : Judges Γ i I) (hj : Judges Γ j I) (ht : Judges Γ t shape)
    (ef : Conv (first t) i) (es : Conv (second t) j) :
    ∃ p, Judges Γ p (.two .ident (coordinates i j) t) := by
  have r := (shapeTyped Γ).reverse ht (projectTyped ht) (retractionAt ht)
  exact ⟨_,r.conv (.ident (shapeTyped Γ) (coordinatesTyped hi hj) ht)
    (.two (.two (.two (.refl _) ef) es) (.refl _))⟩

theorem pushAt (hx : Judges Γ x (.univ 1)) (hu : Judges Γ u x)
    (hi : Judges Γ i I) (hj : Judges Γ j I) (ht : Judges Γ t shape)
    (hp : Judges Γ p (.two .ident (coordinates i j) t)) :
    ∃ k, Judges Γ k (.two .ident (retractSquare x u i j) (point x u t)) := by
  have r := (overTyped hx hu).ap (coordinatesTyped hi hj) ht hp
  have v := (retractTyped hx).applyFn (gridTyped hx hu hi hj)
  exact ⟨_,r.conv (.ident (baseTyped hx) v (pointTyped hx hu ht))
    (.two (.trans (overBeta _ _ _) (gridBeta _ _ _ _).symm) (overBeta _ _ _))⟩

theorem applyAt (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a ((base x).fn (.univ 0)))
    (hu : Judges Γ u x) (hi : Judges Γ i I) (hj : Judges Γ j I) (ht : Judges Γ t shape)
    (hp : Judges Γ p (.two .ident (retractSquare x u i j) (point x u t))) :
    ∃ k, Judges Γ k (.two .ident (.two .app (pull x a) (grid x u i j))
      (.two .app a (point x u t))) := by
  have v := gridTyped hx hu hi hj
  have w := pointTyped hx hu ht
  have r := ha.ap ((retractTyped hx).applyFn v) w hp
  exact ⟨_,r.conv (.ident (.typeU 0) ((pullTyped hx ha).applyFn v) (ha.applyFn w))
    (.two (pullBeta _ _ _ _ _).symm (.refl _))⟩

theorem bottom (hx : Judges Γ x (.univ 1)) (hu : Judges Γ u x) (ht : Judges Γ t I) :
    ∃ k, Judges Γ k (.two .ident (retractSquare x u t lo) (point x u (.two .app edge01 t))) := by
  have v := (edge01Typed Γ).applyFn ht
  obtain ⟨_,p⟩ := coordinatePath ht (.basic .lo) v (.trans (.one .beta) .fst)
    (.trans (.one (.one .beta)) (.trans (.one .snd) .fst))
  exact pushAt hx hu ht (.basic .lo) v p

theorem right (hx : Judges Γ x (.univ 1)) (hu : Judges Γ u x) (ht : Judges Γ t I) :
    ∃ k, Judges Γ k (.two .ident (retractSquare x u hi t) (point x u (.two .app edge12 t))) := by
  have v := (edge12Typed Γ).applyFn ht
  obtain ⟨_,p⟩ := coordinatePath (.basic .hi) ht v (.trans (.one .beta) .fst)
    (.trans (.one (.one .beta)) (.trans (.one .snd) .fst))
  exact pushAt hx hu (.basic .hi) ht v p

theorem diagonal (hx : Judges Γ x (.univ 1)) (hu : Judges Γ u x) (ht : Judges Γ t I) :
    ∃ k, Judges Γ k (.two .ident (retractSquare x u t t) (point x u (.two .app edge02 t))) := by
  have v := (edge02Typed Γ).applyFn ht
  obtain ⟨_,p⟩ := coordinatePath ht ht v (.trans (.one .beta) .fst)
    (.trans (.one (.one .beta)) (.trans (.one .snd) .fst))
  exact pushAt hx hu ht ht v p

variable (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a ((base x).fn (.univ 0)))
    (hu : Judges Γ u x) (ht : Judges Γ t I)
include hx ha hu ht

theorem pullBottom :
    ∃ k, Judges Γ k (.two .ident (.two .app (pull x a) (grid x u t lo))
      (.two .app a (point x u (.two .app edge01 t)))) := by
  obtain ⟨_,p⟩ := bottom hx hu ht
  exact applyAt hx ha hu ht (.basic .lo) ((edge01Typed Γ).applyFn ht) p
theorem pullRight :
    ∃ k, Judges Γ k (.two .ident (.two .app (pull x a) (grid x u hi t))
      (.two .app a (point x u (.two .app edge12 t)))) := by
  obtain ⟨_,p⟩ := right hx hu ht
  exact applyAt hx ha hu (.basic .hi) ht ((edge12Typed Γ).applyFn ht) p
theorem pullDiagonal :
    ∃ k, Judges Γ k (.two .ident (.two .app (pull x a) (grid x u t t))
      (.two .app a (point x u (.two .app edge02 t)))) := by
  obtain ⟨_,p⟩ := diagonal hx hu ht
  exact applyAt hx ha hu ht ht ((edge02Typed Γ).applyFn ht) p

end RSTT.FlatParameters.Derivation.Triangle39
