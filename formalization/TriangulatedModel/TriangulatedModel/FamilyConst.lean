import TriangulatedModel.RelativeLifts

/-!
# Constant functions on a family of regions

In the context S the map p → (r → p) sends an element to the
constant function. The lifting problem for this map is exactly
a relative extension of a section of p along a union of contexts.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory


namespace Simplicial.Family
open Universe.Split
variable {S A C : Cubes.{u}} (r p : Over S) {x y : Over S} (j : x ⟶ y)

def const : p ⟶ maps r p := (adj r).homEquiv _ _ (fst r p)

def Extends : Prop :=
  ∀ (a : x.left ⟶ p.left) (b : pullback y.hom r.hom ⟶ p.left),
    a ≫ p.hom = x.hom → b ≫ p.hom = first y r ≫ y.hom →
    first x r ≫ a = changeBase j r ≫ b →
    ∃ c : y.left ⟶ p.left, j.left ≫ c = a ∧ first y r ≫ c = b ∧ c ≫ p.hom = y.hom

theorem compare (a : x ⟶ p) (b : (product r).obj y ⟶ p) :
    a ≫ const r p = j ≫ (adj r).homEquiv _ _ b ↔
    first x r ≫ a.left = changeBase j r ≫ b.left := by
  rw [const, ← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left,
    Equiv.apply_eq_iff_eq]
  exact ⟨fun e => (change_first a r).symm.trans (congrArg (fun t => Over.Hom.left t) e),
    fun w => Over.OverMorphism.ext ((change_first a r).trans w)⟩

theorem constant (c : y ⟶ p) (b : (product r).obj y ⟶ p) :
    c ≫ const r p = (adj r).homEquiv _ _ b ↔ first y r ≫ c.left = b.left := by
  rw [const, ← Adjunction.homEquiv_naturality_left, Equiv.apply_eq_iff_eq]
  exact ⟨fun e => (change_first c r).symm.trans (congrArg (fun t => Over.Hom.left t) e),
    fun w => Over.OverMorphism.ext ((change_first c r).trans w)⟩

theorem of_rlp (t : HasLiftingProperty j.left (const r p).left) : Extends r p j := by
  intro a b l w e
  let m : x ⟶ p := Over.homMk a l
  let n : (product r).obj y ⟶ p := Over.homMk b (w.trans pullback.condition)
  let z := (adj r).homEquiv _ _ n
  have sq : CommSq m.left j.left (const r p).left z.left :=
    ⟨congrArg (fun u => Over.Hom.left u) ((compare r p j m n).mpr e)⟩
  let c : y ⟶ p := Over.homMk sq.lift (by
    rw [← Over.w (const r p), ← Category.assoc, sq.fac_right, Over.w])
  exact ⟨c.left,sq.fac_left,(constant r p c n).mp (Over.OverMorphism.ext sq.fac_right),Over.w c⟩

theorem to_rlp (i : A ⟶ C)
    (h : ∀ (f : C ⟶ S), Extends r p (show Over.mk (i ≫ f) ⟶ Over.mk f from Over.homMk i rfl)) :
    HasLiftingProperty i (const r p).left := by
  constructor
  intro a z sq
  let f := z ≫ (maps r p).hom
  let m : Over.mk (i ≫ f) ⟶ p := Over.homMk a (by
    rw [← Over.w (const r p), ← Category.assoc a, sq.w, Category.assoc]
    rfl)
  let v : Over.mk f ⟶ maps r p := Over.homMk z rfl
  let j : Over.mk (i ≫ f) ⟶ Over.mk f := Over.homMk i rfl
  let n := ((adj r).homEquiv _ _).symm v
  have e : m ≫ const r p = j ≫ (adj r).homEquiv _ _ n := by
    unfold n
    rw [Equiv.apply_symm_apply]
    exact Over.OverMorphism.ext sq.w
  obtain ⟨c,l,w,g⟩ := h f m.left n.left (Over.w m)
    ((Over.w n).trans pullback.condition.symm) ((compare r p j m n).mp e)
  let u : Over.mk f ⟶ p := Over.homMk c g
  have d : u ≫ const r p = v :=
    ((constant r p u n).mpr w).trans (Equiv.apply_symm_apply _ _)
  exact CommSq.HasLift.mk' ⟨c,l,congrArg (fun t => Over.Hom.left t) d⟩

end Simplicial.Family
end RSTT.Triangulated
