import TriangulatedModel.Comparable

/-!
# The cubical nerve of a finite poset

Test all maps from the shapes, held constant in the vertical
direction. At a finite chain this is a represented simplex. The
empty poset gives an initial object.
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


open MonoidalCategory

namespace Simplicial

def nerve (α : Type) [PartialOrder α] : Cubes.{u} where
  obj P := (Functor.const _).obj (ULift.{u} (P.unop.points →o α))
  map f := { app := fun _ => ↾fun g => ⟨g.down.comp f.unop⟩, naturality := by intros; rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

variable {α β γ : Type} [PartialOrder α] [PartialOrder β] [PartialOrder γ]

def post (f : α →o β) : nerve.{u} α ⟶ nerve β where
  app _ := { app := fun _ => ↾fun g => ⟨f.comp g.down⟩, naturality := by intros; rfl }
  naturality := by intros; rfl

theorem post_mono (f : α →o β) (h : Function.Injective f) : Mono (post.{u} f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro P
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  intro x y e
  apply ULift.ext
  apply OrderHom.ext
  funext z
  apply h
  exact congrArg (fun g : ULift.{u} (P.unop.points →o β) => g.down z) e

def rename (f : α ≃o β) : nerve.{u} α ≅ nerve β where
  hom := post ⟨f,f.monotone⟩
  inv := post ⟨f.symm,f.symm.monotone⟩
  hom_inv_id := by
    ext P d x
    apply ULift.ext
    apply OrderHom.ext
    funext z
    exact f.symm_apply_apply (x.down z)
  inv_hom_id := by
    ext P d x
    apply ULift.ext
    apply OrderHom.ext
    funext z
    exact f.apply_symm_apply (x.down z)

def nerveInitial [IsEmpty α] : IsInitial (nerve.{u} α) := by
  apply CategoryTheory.Functor.isInitial
  intro P
  apply CategoryTheory.Functor.isInitial
  intro d
  let elim : ∀ T : Type u, ULift.{u} (P.unop.points →o α) ⟶ T :=
    fun _ => ↾fun x => isEmptyElim (x.down (Interval.origin P.unop))
  refine IsInitial.ofUniqueHom elim ?_
  intro T m
  apply ConcreteCategory.hom_ext
  intro x
  exact isEmptyElim (x.down (Interval.origin P.unop))

def empty_mapping [IsEmpty α] (X : Cubes.{u}) :
    IsTerminal ((mapping (nerve α)).obj X) := by
  have l (K : SSet.{u}) : IsInitial (nerve α ⊗ constant.obj K) :=
    nerveInitial.isInitialObj (tensorRight (constant.obj K)) _
  refine IsTerminal.ofUniqueHom (fun K => family _ _ K ((l K).to X)) ?_
  intro K m
  apply (family _ _ K).symm.injective
  exact (l K).hom_ext _ _

variable {X Y A B : Cubes.{u}}

theorem iso_weak (f : X ⟶ Y) (e : A ≅ B) (h : WeakEquivalence ((mapping A).map f)) :
    WeakEquivalence ((mapping B).map f) := by
  have : IsIso (along e.hom X) := by
    change IsIso (point.map ((MonoidalClosed.internalHom.map e.hom.op).app X))
    infer_instance
  have : IsIso (along e.hom Y) := by
    change IsIso (point.map ((MonoidalClosed.internalHom.map e.hom.op).app Y))
    infer_instance
  exact weakEquivalence_of_postcomp_of_fac (square e.hom f).symm

theorem chain (f : X ⟶ Y)
    (h : ∀ n, WeakEquivalence (f.app (op (Shape.chain ⦋n⦌))))
    (α : Type) [PartialOrder α] [Fintype α] (total : ∀ x y : α, x ≤ y ∨ y ≤ x) :
    WeakEquivalence ((mapping (nerve α)).map f) := by
  classical
  cases isEmpty_or_nonempty α with
  | inl he =>
    have : IsIso ((mapping (nerve α)).map f) :=
      isIso_of_isTerminal (empty_mapping X) (empty_mapping Y) _
    infer_instance
  | inr he =>
    let _ : LinearOrder α := { (inferInstance : PartialOrder α) with
      le_total := total
      toDecidableLE := Classical.decRel _ }
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := α)).ne'
    let e := Fintype.orderIsoFinOfCardEq α hn
    exact iso_weak f (rename e) ((Represent.weak (Shape.chain ⦋n⦌) f).mpr (h n))

end Simplicial
end RSTT.Triangulated
