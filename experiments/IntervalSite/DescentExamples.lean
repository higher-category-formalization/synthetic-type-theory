import TriangulatedModel.ThickInternal

open CategoryTheory Opposite Limits MonoidalClosed TinyInterval.Derived
open RSTT.IntervalSite
open scoped Simplicial TinyInterval.Derived

universe u
noncomputable section
variable {X Y Z E B W K : Spaces.{u}} {P : Object} {V : SSet.{u}}

example (w : Test P) (h : w.OnSimplices) (x : X ⟶ represented P)
    {p : E ⟶ B} (k : Sections.Local p) : Sections.Stable p (w.inclusion x) :=
  w.descent_sections h x k

example (m : Y ⟶ X) [Mono m] (h : CoversChains m) (a : panel P V ⟶ X)
    (b : W ⟶ panel P V) {p : E ⟶ B} (k : Sections.Local p) :
    Sections.Stable p (pullback.fst (b ≫ a) m) :=
  panel_sections h a b k

example (m : Y ⟶ X) [IsIso (onChains.map m)] (k : Local Z) (f : Y ⟶ Z) :
    ∃! g : X ⟶ Z, m ≫ g = f := by
  have e := inverts_all m k
  obtain ⟨g,h⟩ := e.surjective f
  exact ⟨g,h,fun _ a => e.injective (a.trans h.symm)⟩

example (m : Y ⟶ X) [IsIso (onChains.map m)] (p : E ⟶ B)
    (h : Local E) (k : Local B) (a : K ⟶ (ihom X).obj B) :
    IsIso (Sections.restrict p m a _ rfl) :=
  section_iso m p h k a

example (Z : Spaces.{u}) : Local Z ↔ IsIso (includeChains.unit.app Z) := local_iff
