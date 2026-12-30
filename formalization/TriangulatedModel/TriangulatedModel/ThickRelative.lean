import TriangulatedModel.ThickSections

/-! The finite comparison argument also applies to section spaces
of a dependent family. Precomposition is tested after arbitrary
parameter change into the base function space. -/

open CategoryTheory Limits MonoidalClosed HomotopicalAlgebra HigherToposTheory
open scoped Simplicial TinyInterval.Derived SSet.modelCategoryQuillen
namespace RSTT.IntervalSite.Sections
noncomputable section
universe u
attribute [local instance] kanQuillenModelCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 560000

variable {X Y Z W K E B : Spaces.{u}}

def Stable (p : E ⟶ B) (m : Y ⟶ X) :=
  ∀ ⦃K : Spaces.{u}⦄ (a : K ⟶ (ihom X).obj B) (b : K ⟶ (ihom Y).obj B)
    (e : a ≫ (pre m).app B = b), WeakEquivalence (restrict p m a b e)

def Local (p : E ⟶ B) :=
  ∀ ⦃X : Spaces.{u}⦄ (i j : X ⟶ interval), Stable p (incl i j)

theorem cancel {p : E ⟶ B} {m : Y ⟶ X} {n : W ⟶ Y} {k : W ⟶ Z} {l : Z ⟶ X}
    (w : n ≫ m = k ≫ l) (hn : Stable p n) (hk : Stable p k) (hl : Stable p l) :
    Stable p m := by
  intro K a b e
  let c := a ≫ (pre l).app B
  let d := b ≫ (pre n).app B
  have f : a ≫ (pre (n ≫ m)).app B = d := by
    rw [pre_map,NatTrans.comp_app,← Category.assoc,e]
  have g : a ≫ (pre (k ≫ l)).app B = d := w ▸ f
  have t : c ≫ (pre k).app B = d := by
    rw [pre_map,NatTrans.comp_app,← Category.assoc] at g
    exact g
  have square : restrict p m a b e ≫ restrict p n b d rfl =
      restrict p l a c rfl ≫ restrict p k c d t :=
    (comp e rfl g w).trans (comp rfl t g rfl).symm
  have := hk c d t
  have := hl a c rfl
  have := hn b d rfl
  exact weakEquivalence_of_postcomp_of_fac square

def relative {p : E ⟶ B} (h : Local p) : Cover.Rule.{u} where
  holds _ _ m := Stable p m
  iso _ _ _ _ := by
    intro K a b e
    have := iso (p := p) e
    infer_instance
  extend _ _ m i j s :=
    cancel (n := incl (m ≫ i) (m ≫ j)) (k := Cover.submap m i j) (l := incl i j)
      rfl (h _ _) s (h _ _)

theorem sieve {P : Object} {p : E ⟶ B} (h : Local p) (w : Test P) (x : X ⟶ represented P)
    (s : w.Covered) : Stable p (w.inclusion x) :=
  w.applies x s (relative h)

theorem unary {P : Object} {p : E ⟶ B} (h : Local p) (F : represented P ⟶ shift.obj interval)
    (a : X ⟶ represented P) (i : X ⟶ interval) :
    Stable p (witness F a i) :=
  sieve h _ _ (estimate_covered _)

theorem right_local {U V : TinyInterval.Derived.Simplices.{u}} (p : U ⟶ V) :
    Local (fromChains.map p) := by
  intro X i j K a b e
  have := comparison_iso i j
  have := Cover.chain_cancellative (incl i j) U
  have := Cover.chain_cancellative (incl i j) V
  have := iso_of_pre (p := fromChains.map p) e
  infer_instance

end
end RSTT.IntervalSite.Sections
