import TriangulatedModel.BoundaryChange

/-! # Naturality of boundary terms, including the actual path over the common source -/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory


namespace Binder.Along
variable {X Y X' Y' : Cubes.{u}} {A : Family X} {A' : Family Y}
    {f : Y ⟶ X} {k : A'.total ⟶ A.total} (h : Along A A' f k)
    {i : Y' ⟶ X'} {a : X' ⟶ A.total} {b : Y' ⟶ A'.total}
include h

theorem compare (p : b ≫ A'.projection ≫ f = i ≫ a ≫ A.projection)
    (t : Element.mk A'.d (b ≫ A'.coord) = ⟨A.d,i ≫ a ≫ A.coord⟩) :
    b ≫ k = i ≫ a := by
  apply A.square.hom_ext
  · rw [Category.assoc,Category.assoc]
    have ht : (Element.mk A'.d (b ≫ A'.coord)) = ⟨A.d,b ≫ k ≫ A.coord⟩ :=
      congrArg (Element.pull · b) h.term
    exact eq_of_heq (Element.mk.inj (ht.symm.trans t)).2
  · rw [Category.assoc,Category.assoc,h.base,p]

theorem covariant (p : b ≫ k = i ≫ a) :
    Element.mk A'.d (b ≫ A'.coord) = ⟨A.d,i ≫ a ≫ A.coord⟩ := by
  have hh : Element.mk A'.d (b ≫ A'.coord) = ⟨A.d,b ≫ k ≫ A.coord⟩ :=
    congrArg (Element.pull · b) h.term
  rw [hh,← Category.assoc,p,Category.assoc]

end Binder.Along

namespace Boundary
open Binder
variable {X Y : Cubes.{u}} {B C : Family X} {B' C' : Family Y} {f : Y ⟶ X}
    {a b : B.Value} {a' b' : B'.Value} (e : B' = B.pull f) (ha : Over a a' f)
    (hb : Over b b' f)
include e ha hb

theorem coords_pull :
    coords B' a' b' ≫ twice e = f ≫ coords B a b := by
  apply (lifted (again_pull e)).compare
  · rw [coords_first_assoc,coords_first]
    exact (lifted e).graph ha
  · rw [coords,coords,Family.pair_coord,Family.pair_coord]
    exact hb

variable {m : (C.pull B.projection).Value} {m' : (C'.pull B'.projection).Value}
    (u : C' = C.pull f) (h : Over m m' (Binder.lift e))
    {p : (C.identity (B.atArg C m a) (B.atArg C m b)).Value}
    {p' : (C'.identity (B'.atArg C' m' a') (B'.atArg C' m' b')).Value}
    (hp : Over p p' f)
include u h hp

theorem triple_pull :
    triple B' C' m' a' b' p' ≫ Binder.lift (condition_pull e u h) =
      f ≫ triple B C m a b p := by
  apply (lifted (condition_pull e u h)).compare
  · rw [triple_proj_assoc,triple_proj]
    exact coords_pull e ha hb
  · rw [triple_path,triple_path]
    exact hp

theorem pack_pull :
    Over (pack B C m a b p) (pack B' C' m' a' b' p') f := by
  have j : (triple B' C' m' a' b' p' ≫ (encode B' C' m').hom) ≫
      Binder.lift (pairs_pull e u h) =
      f ≫ triple B C m a b p ≫ (encode B C m).hom := by
    rw [Category.assoc,encode_pull e u h,← Category.assoc,triple_pull e ha hb u h hp,Category.assoc]
  have s := (lifted (pairs_pull e u h)).covariant j
  rw [Category.assoc,Category.assoc] at s
  exact s

end Boundary
end RSTT.Triangulated.Context
