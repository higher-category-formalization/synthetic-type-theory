import TriangulatedModel.Realignment
/-!
# Codiscrete spaces and finite products

At an arbitrary indexing object sharp takes the power of a vertical
space by the finite set of vertices. Finite powers carry trivial
cofibrations to trivial cofibrations even for nonfibrant inputs.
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

namespace Modal
open MonoidalCategory

variable {K L : SSet.{u}} {α β : Type}

def copies (α : Type) (K : SSet.{u}) : SSet.{u} where
  obj d := α → K.obj d
  map i := ↾fun f a => K.map i (f a)
  map_id d := by
    ext x a
    exact ConcreteCategory.congr_hom (K.map_id d) _
  map_comp i j := by
    ext x a
    exact ConcreteCategory.congr_hom (K.map_comp i j) _

def copyMap (α : Type) (f : K ⟶ L) : copies α K ⟶ copies α L where
  app d := ↾fun x a => f.app d (x a)
  naturality := by
    intro d e i
    ext x
    funext a
    exact ConcreteCategory.congr_hom (f.naturality i) _

def reindex (e : α ≃ β) (K : SSet.{u}) : copies α K ≅ copies β K where
  hom := { app := fun _ => ↾fun f b => f (e.symm b), naturality := by intros; rfl }
  inv := { app := fun _ => ↾fun f a => f (e a), naturality := by intros; rfl }
  hom_inv_id := by
    ext d x
    funext a
    exact congrArg x (e.symm_apply_apply a)
  inv_hom_id := by
    ext d x
    funext b
    exact congrArg x (e.apply_symm_apply b)

def extra (α : Type) (K : SSet.{u}) : copies (Option α) K ≅ K ⊗ copies α K where
  hom := { app := fun _ => ↾fun f => (f none, fun a => f (some a)), naturality := by intros; rfl }
  inv :=
    { app := fun _ => ↾fun x b => match b with
        | none => x.1
        | some a => x.2 a
      naturality := by
        intro d e i
        ext x
        funext b
        cases b <;> rfl }
  hom_inv_id := by
    ext d x
    funext b
    cases b <;> rfl
  inv_hom_id := by ext d x <;> rfl

theorem finite_products (f : K ⟶ L) (h : SSet.anodyneExtensions f)
    (α : Type) [Finite α] : SSet.anodyneExtensions (copyMap α f) := by
  induction α using Finite.induction_empty_option with
  | of_equiv e ih =>
    exact (SSet.anodyneExtensions.arrow_mk_iso_iff
      (Arrow.isoMk (reindex e K) (reindex e L) rfl :
        Arrow.mk (copyMap _ f) ≅ Arrow.mk (copyMap _ f))).mp ih
  | h_empty =>
    have : IsIso (copyMap PEmpty f) := by
      let inv : copies PEmpty L ⟶ copies PEmpty K :=
        { app := fun _ => ↾fun _ e => PEmpty.elim e
          naturality := by
            intros
            ext x
            funext e
            exact PEmpty.elim e }
      refine ⟨inv,?_,?_⟩ <;> ext d x <;> funext e <;> exact PEmpty.elim e
    exact SSet.anodyneExtensions.of_isIso _
  | @h_option α _ ih =>
    have w := SSet.anodyneExtensions.comp_mem _ _
      (h.whiskerRight (copies α K)) (ih.whiskerLeft L)
    exact (SSet.anodyneExtensions.arrow_mk_iso_iff
      (Arrow.isoMk (extra α K) (extra α L) rfl :
        Arrow.mk (copyMap (Option α) f) ≅ Arrow.mk ((f ▷ copies α K) ≫ L ◁ copyMap α f))).mpr w

theorem vertices_finite (P : Shape) : Finite (star ⟶ P) := by
  have : Finite P.points := by
    induction P with
    | chain d => exact inferInstanceAs (Finite (Fin (d.len + 1)))
    | next P h => exact inferInstanceAs (Finite (P.points × Fin 2))
  let atZero : (star ⟶ P) → P.points := fun f =>
    (show star.points →o P.points from f) (0 : Fin 1)
  apply Finite.of_injective atZero
  intro f g h
  apply OrderHom.ext
  funext i
  rw [show i = (0 : Fin 1) from @Subsingleton.elim (Fin 1) _ i _]
  exact h

theorem sharp_trivial {X Y : Cubes.{u}} (i : X ⟶ Y) (h : trivialCofibrations _ i) :
    trivialCofibrations _ (sharp.map i) := by
  obtain ⟨c,w⟩ := (mem_trivialCofibrations_iff _).mp h
  have a := (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences
    (i.app (op star))).mpr
      ⟨(NatTrans.mono_iff_mono_app _).mp ((cof_iff _).mp c) (op star),
        (weakEquivalence_iff _).mp ((weak_iff _).mp w (op star))⟩
  have r (j : Shapeᵒᵖ) : trivialCofibrations _ ((sharp.map i).app j) := by
    have := vertices_finite j.unop
    exact (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).mp
      (finite_products _ a (star ⟶ j.unop))
  change cofibrations _ _ ∧ weakEquivalences _ _
  rw [(classes _).cof, (classes _).weak]
  exact ⟨fun j => (r j).1,fun j => (r j).2⟩

end Modal
end RSTT.Triangulated
