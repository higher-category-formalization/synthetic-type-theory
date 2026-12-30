import DirectedInverse.Ends
import HigherToposTheory.Chapter1.RealizedKanComparison

/-!
# Vertical homotopies in varying contexts
-/
open CategoryTheory HigherToposTheory Opposite
open scoped Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Inverse
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Families.Covariant Transfer.Geometric
universe u v w r
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000


variable {X Y B E : Double.{u}}

structure Deformation (f g : Hom X Y) where
  run : Hom (prod X Vertical.interval) Y
  start : run.comp (V.endpoint X 0) = f
  finish : run.comp (V.endpoint X 1) = g

namespace Deformation

def stage {f g : Hom X Y} (h : Deformation f g) (m : SimplexCategoryᵒᵖ) :
    SSet.Homotopy ((map f).app m) ((map g).app m) where
  h := {
    app := fun _ => TypeCat.ofHom fun z => h.run.app (z.1,Reedy.decode z.2)
    naturality := by
      intro i j a
      ext z
      exact h.run.nat (.id _) (Reedy.read a.unop) (z.1,Reedy.decode z.2) }
  h₀ := by ext i z; exact Hom.at h.start z
  h₁ := by ext i z; exact Hom.at h.finish z
  rel := by ext i z; exact z.1.property.elim

theorem weak {f : Hom X Y} {g : Hom Y X}
    (a : Deformation (g.comp f) (.id X)) (b : Deformation (f.comp g) (.id Y)) :
    Levelwise f := by
  change ∀ m, simplicialGeometricWeakEquivalences ((map f).app m)
  intro m
  exact simplicialGeometricWeakEquivalences_of_homotopyInverse
    ⟨(map g).app m,⟨a.stage m⟩,⟨b.stage m⟩⟩

def verticalEnds (X : Double) := join (V.endpoint X 0) (V.endpoint X 1)

theorem mono : Mono (map (verticalEnds X)) := by
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro m
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro n
  apply (mono_iff_injective _).mpr
  rintro (x|x) (y|y) e
  · exact congrArg Sum.inl (congrArg Prod.fst e)
  · exact False.elim ((by decide : (0 : Fin 2) ≠ 1)
      (congrArg (fun z : (prod X Vertical.interval).level m.unop.len n.unop.len =>
        (show Transfer.Arrow _ 1 from z.2) 0) e))
  · exact False.elim ((by decide : (1 : Fin 2) ≠ 0)
      (congrArg (fun z : (prod X Vertical.interval).level m.unop.len n.unop.len =>
        (show Transfer.Arrow _ 1 from z.2) 0) e))
  · exact congrArg Sum.inr (congrArg Prod.fst e)

theorem connect {p : Hom E B} (hp : Triv p) {a b : Hom X E} (e : p.comp a = p.comp b) :
    ∃ h : Deformation a b, p.comp h.run = (p.comp a).comp (fst X Vertical.interval) := by
  rw [Triv,isReedyTrivialFibration_iff_rlp_monomorphisms] at hp
  have l := (lifting (verticalEnds X) p).mpr (hp _ mono)
  have pe : p.comp (join a b) =
      ((p.comp a).comp (fst X Vertical.interval)).comp (verticalEnds X) := by
    apply Hom.ext
    rintro m n (x|x)
    · rfl
    · exact Hom.at e.symm x
  obtain ⟨h,hh,he⟩ := l _ _ pe
  exact ⟨⟨h,congrArg (fun v => Hom.comp v (leftSide X)) hh,
    congrArg (fun v => Hom.comp v (rightSide X)) hh⟩,he⟩

end Deformation

end
end RSTT.Simplicial.DirectedUniverse.Inverse
