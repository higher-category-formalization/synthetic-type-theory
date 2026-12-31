import FlatParameters.Triangle39Wedge

/-! The extra sides of the retracted square are the diagonal and the last vertex. The shared endpoints are compared by internal paths. -/
namespace RSTT.FlatParameters.Derivation.Triangle39
open TT
open RelativeGluing (Product sub_Product productTyped)
open Triangle (I shape first second shapeTyped)
set_option maxRecDepth 32000
set_option maxHeartbeats 3400000
set_option pp.maxSteps 1500
variable {Γ : Env} {x u a b i j z t p : Expr}
theorem normalize (hi : Judges Γ i I) (hj : Judges Γ j I)
    (hz : Judges Γ z I) (hp : Judges Γ p (.two .ident (join i j) z)) :
    ∃ k, Judges Γ k (.two .ident (coordinates i j) (coordinates z j)) := by
  obtain ⟨_,q⟩ := verticalPoint hi hj
  have t := joinTyped hi hj
  have b := ((acrossTyped hj).ap t hz hp).conv
    (.ident (shapeTyped Γ) (coordinatesTyped t hj) (coordinatesTyped hz hj))
    (.two (acrossBeta _ _) (acrossBeta _ _))
  exact ⟨_,(shapeTyped Γ).concat (coordinatesTyped hi hj) (coordinatesTyped t hj)
    (coordinatesTyped hz hj) q b⟩

theorem leftPoint (ht : Judges Γ t I) :
    ∃ k, Judges Γ k (.two .ident (coordinates lo t) (.two .app edge02 t)) := by
  obtain ⟨_,p⟩ := normalize (.basic .lo) ht ht ((Relative.Lattice.joinBTyped Γ).app ht)
  have d := (edge02Typed Γ).applyFn ht
  obtain ⟨_,q⟩ := coordinatePath ht ht d (.trans (.one .beta) .fst)
    (.trans (.one (.one .beta)) (.trans (.one .snd) .fst))
  exact ⟨_,(shapeTyped Γ).concat (coordinatesTyped (.basic .lo) ht)
    (coordinatesTyped ht ht) d p q⟩

theorem topPoint (ht : Judges Γ t I) :
    ∃ k, Judges Γ k (.two .ident (coordinates t hi) (.two .app edge12 hi)) := by
  have h : Judges Γ hi I := .basic .hi
  obtain ⟨_,p⟩ := normalize ht h h ((GluingHorn.cappedTyped Γ).app ht)
  have d := (edge12Typed Γ).applyFn h
  obtain ⟨_,q⟩ := coordinatePath h h d (.trans (.one .beta) .fst)
    (.trans (.one (.one .beta)) (.trans (.one .snd) .fst))
  exact ⟨_,(shapeTyped Γ).concat (coordinatesTyped ht h) (coordinatesTyped h h) d p q⟩

theorem left (hx : Judges Γ x (.univ 1)) (hu : Judges Γ u x) (ht : Judges Γ t I) :
    ∃ k, Judges Γ k (.two .ident (retractSquare x u lo t) (point x u (.two .app edge02 t))) := by
  obtain ⟨_,p⟩ := leftPoint ht
  exact pushAt hx hu (.basic .lo) ht ((edge02Typed Γ).applyFn ht) p
theorem top (hx : Judges Γ x (.univ 1)) (hu : Judges Γ u x) (ht : Judges Γ t I) :
    ∃ k, Judges Γ k (.two .ident (retractSquare x u t hi) (point x u (.two .app edge12 hi))) := by
  obtain ⟨_,p⟩ := topPoint ht
  exact pushAt hx hu ht (.basic .hi) ((edge12Typed Γ).applyFn (.basic .hi)) p

theorem pullLeft (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a ((base x).fn (.univ 0)))
    (hu : Judges Γ u x) (ht : Judges Γ t I) :
    ∃ k, Judges Γ k (.two .ident (.two .app (pull x a) (grid x u lo t))
      (.two .app a (point x u (.two .app edge02 t)))) := by
  obtain ⟨_,p⟩ := left hx hu ht
  exact applyAt hx ha hu (.basic .lo) ht ((edge02Typed Γ).applyFn ht) p
theorem pullTop (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a ((base x).fn (.univ 0)))
    (hu : Judges Γ u x) (ht : Judges Γ t I) :
    ∃ k, Judges Γ k (.two .ident (.two .app (pull x a) (grid x u t hi))
      (.two .app a (point x u (.two .app edge12 hi)))) := by
  obtain ⟨_,p⟩ := top hx hu ht
  exact applyAt hx ha hu ht (.basic .hi) ((edge12Typed Γ).applyFn (.basic .hi)) p

theorem vertex {c d k q : Expr} {n : Nat} (hc : Judges Γ c (.univ n))
    (hz : Judges Γ z c) (hd : Judges Γ d c) (hk : Judges Γ k c)
    (hp : Judges Γ p (.two .ident z d)) (hq : Judges Γ q (.two .ident z k)) :
    ∃ v, Judges Γ v (.two .ident d k) :=
  ⟨_,hc.concat hd hz hk (hc.reverse hz hd hp) hq⟩

variable (hx : Judges Γ x (.univ 1)) (hu : Judges Γ u x)
include hx hu
theorem origin :
    ∃ v, Judges Γ v (.two .ident (point x u (.two .app edge01 lo))
      (point x u (.two .app edge02 lo))) := by
  obtain ⟨_,p⟩ := bottom hx hu (.basic .lo)
  obtain ⟨_,q⟩ := diagonal hx hu (.basic .lo)
  exact vertex (baseTyped hx) ((retractTyped hx).applyFn (gridTyped hx hu (.basic .lo) (.basic .lo)))
    (pointTyped hx hu ((edge01Typed Γ).applyFn (.basic .lo)))
    (pointTyped hx hu ((edge02Typed Γ).applyFn (.basic .lo))) p q
theorem middle :
    ∃ v, Judges Γ v (.two .ident (point x u (.two .app edge01 hi))
      (point x u (.two .app edge12 lo))) := by
  obtain ⟨_,p⟩ := bottom hx hu (.basic .hi)
  obtain ⟨_,q⟩ := right hx hu (.basic .lo)
  exact vertex (baseTyped hx) ((retractTyped hx).applyFn (gridTyped hx hu (.basic .hi) (.basic .lo)))
    (pointTyped hx hu ((edge01Typed Γ).applyFn (.basic .hi)))
    (pointTyped hx hu ((edge12Typed Γ).applyFn (.basic .lo))) p q
theorem last :
    ∃ v, Judges Γ v (.two .ident (point x u (.two .app edge12 hi))
      (point x u (.two .app edge02 hi))) := by
  obtain ⟨_,p⟩ := right hx hu (.basic .hi)
  obtain ⟨_,q⟩ := diagonal hx hu (.basic .hi)
  exact vertex (baseTyped hx) ((retractTyped hx).applyFn (gridTyped hx hu (.basic .hi) (.basic .hi)))
    (pointTyped hx hu ((edge12Typed Γ).applyFn (.basic .hi)))
    (pointTyped hx hu ((edge02Typed Γ).applyFn (.basic .hi))) p q

end RSTT.FlatParameters.Derivation.Triangle39
