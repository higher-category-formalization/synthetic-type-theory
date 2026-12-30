import TriangulatedModel.Products

/-!
# Relative universal property of dependent evaluation

The presented domain of a section can be any pullback, so the same
uniqueness equation works for a section restricted to a subobject.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Products
open scoped Universe
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
attribute [local instance] kanQuillenModelCategory

variable {B E D X P : Cubes.{u}} (p : E ⟶ B) (q : D ⟶ E)

abbrev ev := evaluate p q (display p q) (𝟙 _) (Category.id_comp _)

@[reassoc] theorem ev_over : ev p q ≫ q = pullback.snd (display p q) p :=
  evaluate_over _ _ _ _ _

theorem ev_reindex (x : X ⟶ B) (a : X ⟶ object p q) (h : a ≫ display p q = x) :
    argument p h ≫ ev p q = evaluate p q x a h := by
  let j : Over.mk x ⟶ result p q := Over.homMk a h
  let e := (adj p).homEquiv_naturality_left_symm j (𝟙 (result p q))
  rw [Category.comp_id] at e
  exact (congrArg (fun t => Over.Hom.left t) e).symm

theorem universal {m : P ⟶ E} {d : P ⟶ X} {x : X ⟶ B}
    (s : IsPullback m d p x) (g : P ⟶ D) (w : g ≫ q = m) :
    ∃! a : X ⟶ object p q, a ≫ display p q = x ∧
      ∃ k : P ⟶ pullback (display p q) p, k ≫ pullback.fst _ _ = d ≫ a ∧
        k ≫ pullback.snd _ _ = m ∧ k ≫ ev p q = g := by
  let e := s.flip.isoPullback
  let f := e.inv ≫ g
  have h : f ≫ q = pullback.snd x p := by
    unfold f; rw [Category.assoc,w]
    exact s.flip.isoPullback_inv_snd
  let a := abstraction p q x f h
  have ax : a ≫ display p q = x := abstraction_over _ _ _ _ _
  let L (b : X ⟶ object p q) (t : b ≫ display p q = x) := e.hom ≫ argument p t
  have fst (b : X ⟶ object p q) (t : b ≫ display p q = x) :
      L b t ≫ pullback.fst _ _ = d ≫ b := by
    have k : argument p t ≫ pullback.fst _ _ = pullback.fst x p ≫ b := pullback.lift_fst _ _ _
    unfold L; rw [Category.assoc,k,← Category.assoc]
    exact congrArg (· ≫ b) s.flip.isoPullback_hom_fst
  have snd (b : X ⟶ object p q) (t : b ≫ display p q = x) :
      L b t ≫ pullback.snd _ _ = m := by
    have k : argument p t ≫ pullback.snd _ _ = pullback.snd x p := pullback.lift_snd _ _ _
    unfold L; rw [Category.assoc,k]
    exact s.flip.isoPullback_hom_snd
  refine ⟨a,⟨ax,L a ax,fst a ax,snd a ax,?_⟩,?_⟩
  · unfold L; rw [Category.assoc,ev_reindex,show evaluate p q x a ax = f from beta _ _ _ _ _]
    exact e.hom_inv_id_assoc _
  · rintro b ⟨t,k,u,v,z⟩
    have y : k = L b t := pullback.hom_ext (u.trans (fst b t).symm) (v.trans (snd b t).symm)
    rw [y] at z; unfold L at z; rw [Category.assoc,ev_reindex] at z
    let b' : Over.mk x ⟶ result p q := Over.homMk b t
    let a' : Over.mk x ⟶ result p q := Over.homMk a ax
    suffices b' = a' from congrArg (fun t => Over.Hom.left t) this
    apply ((adj p).homEquiv _ (Over.mk q)).symm.injective
    apply Over.OverMorphism.ext
    change evaluate p q x b t = evaluate p q x a ax
    rw [show evaluate p q x a ax = f from beta _ _ _ _ _]
    exact (e.inv_hom_id_assoc _).symm.trans (congrArg (e.inv ≫ ·) z)

end RSTT.Triangulated.Products
