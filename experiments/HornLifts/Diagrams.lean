import HornLifts

/-! # Lifting entire diagrams from the marked slice -/

open CategoryTheory SSet HigherToposTheory
open RSTT.Grothendieck.HornLifts.Diagrams
open scoped Simplicial

universe u

variable {B : SSet.{u}}

/-- The prescribed edge condition forces a lift including all
coherences of a diagram indexed by an arbitrary simplicial set. -/
example {K : SSet.{u+1}} (f : K ⟶ simplicialNerveFunctor.obj (ambient B))
    (hv : ∀ k : K _⦋0⦌, Vertical (coherentNerveVertexEquiv _ (f.app _ k)))
    (he : ∀ e : Δ[1] ⟶ K, NerveEdgeSatisfies Carries (e ≫ f)) :
    ∃! g : K ⟶ simplicialNerveFunctor.obj (category B),
      g ≫ simplicialNerveFunctor.map (inclusion B) = f :=
  (diagram_iff f).mpr ⟨hv, he⟩

/-- An arbitrary map over B gives a morphism between the presentations
in the ambient slice. -/
example {X Y : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    {f : X ⟶ Y} (h : f ≫ q = p) : (arbitrary hp hq h).left.hom = f := rfl
