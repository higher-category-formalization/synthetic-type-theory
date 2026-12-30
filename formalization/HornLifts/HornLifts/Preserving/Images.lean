import HornLifts.Preserving.Embedding

/-! Diagram categories of the non-full slice. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts.Diagrams
open Higher MarkedSSet
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1400
set_option maxHeartbeats 145000

variable {B X Y Z K : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {r : Z ⟶ B}

open MonoidalClosed

variable (B : SSet.{u}) (K : SSet.{u+1})

/-- An entire diagram space in the ambient slice, with higher simplices cut out
by the same object and arrow tests as its vertices. -/
def allowedDiagrams : ((ihom K).obj (slice B)).Subcomplex :=
  Subcomplex.range ((ihom K).map (forgetToSlice B))

def diagramIso :
    (ihom K).obj (preserving B) ≅ (allowedDiagrams B K).toSSet :=
  asIso (Subcomplex.toRange ((ihom K).map (forgetToSlice B)))

theorem diagram_inclusion :
    (diagramIso B K).hom ≫ (allowedDiagrams B K).ι = (ihom K).map (forgetToSlice B) :=
  Subcomplex.toRange_ι _

variable {B K}

private theorem factors_iff {T C D : SSet.{u+1}} (i : C ⟶ D) [Mono i] (f : T ⟶ D) :
    Subcomplex.range f ≤ Subcomplex.range i ↔ ∃! g : T ⟶ C, g ≫ i = f := by
  let a := asIso (Subcomplex.toRange i)
  have he : a.hom ≫ (Subcomplex.range i).ι = i := Subcomplex.toRange_ι i
  have q := liftThrough a (Subcomplex.range i).ι f
  rw [he] at q
  rw [q]
  constructor
  · intro h
    exact ⟨Subcomplex.lift f h,Subcomplex.lift_ι _ _,
      fun y hy => (cancel_mono _).mp (hy.trans (Subcomplex.lift_ι _ _).symm)⟩
  · rintro ⟨g,rfl,_⟩
    intro n _ h
    rcases h with ⟨t,rfl⟩
    exact (g.app n t).2

/-- All arrows of the combined diagram are tested, including those in
the parameter direction. This applies to every simplicial parameter T. -/
theorem diagrams_iff {T : SSet.{u+1}} (f : T ⟶ (ihom K).obj (slice B)) :
    Subcomplex.range f ≤ allowedDiagrams B K ↔ Allowed (uncurry f) := by
  refine Iff.trans ?_ (diagram_iff (uncurry f))
  rw [allowedDiagrams,factors_iff]
  constructor
  · rintro ⟨g,rfl,_⟩
    rw [uncurry_natural_right]
    exact ⟨uncurry g,rfl,fun y h => (cancel_mono _).mp h⟩
  · rintro ⟨g,h,_⟩
    have e : curry g ≫ (ihom K).map (forgetToSlice B) = f := by
      rw [← curry_natural_right,h,curry_uncurry]
    exact ⟨curry g,e,fun y hy => (cancel_mono _).mp (hy.trans e.symm)⟩

end RSTT.Grothendieck.HornLifts.Diagrams
