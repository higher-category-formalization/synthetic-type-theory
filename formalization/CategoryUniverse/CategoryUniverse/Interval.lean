import CategoryUniverse.Directed
import SpaceBridge.Transport
import DirectedUniverse.Criterion

/-! The split fixed-endpoint type for the category universe. -/
open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.CategoryUniverse
open Simplicial.Transfer Simplicial.Transfer.Double Simplicial.Transfer.Reedy
open Simplicial.Split Simplicial.Families Simplicial.DirectedUniverse.Modal.Resolved
open World World.Categories Simplicial.DirectedUniverse.Modal.OpenCodes.Geometry
open RSTT.RezkComparison RSTT.Simplicial.Split.Classified
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000
set_option maxRecDepth 5100
open Simplicial.Transfer.Geometric Simplicial.Families.Covariant Simplicial.DirectedUniverse
open Simplicial.SpaceBridge.Transport
open Simplicial.Families.Universe Simplicial.UniverseExtension
namespace Interval

abbrev lines := Double.power intervalObject Categories.codes.{u}
abbrev pi := pair (atEnd Categories.codes.{u} 0) (atEnd Categories.codes 1)
def prescribe {X : Double.{0}} (b : Hom X (Double.prod Categories.codes.{u} Categories.codes)) :
    Hom (Double.prod X Vertical.ends) Categories.codes where
  app z := if (show Fin 2 from z.2) = (0 : Fin 2) then (b.app z.1).1 else (b.app z.1).2
  nat i j z := by
    let k : Fin 2 := z.2
    change (if k = 0 then (b.app _).1 else (b.app _).2) = _
    split
    · exact congrArg Prod.fst (b.nat i j z.1)
    · exact congrArg Prod.snd (b.nat i j z.1)

theorem solves {X : Double.{0}} (a : Hom X lines.{u}) (b : Hom X (Double.prod Categories.codes.{u} Categories.codes)) :
    pi.comp a = b ↔ (Double.uncurry a).comp (base X Action.both) = prescribe b := by
  constructor
  · intro h
    apply Hom.ext
    rintro m n ⟨x,t⟩
    have e := Hom.at h x
    obtain rfl|rfl := (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) t
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
  · intro h
    exact Hom.ext fun x => Prod.ext (Hom.at h (x,(0 : Fin 2))) (Hom.at h (x,(1 : Fin 2)))

theorem arrow_fib : Fib pi.{u} := by
  have t : Fib (terminalMap Categories.codes.{u}) :=
    (isReedyFibration_iff_isReedyFibrant_of_isTerminal terminalObj _).mpr (Categories.fibrant _)
  have s := (hornTest _).mpr (@Weights.fib _ _ _ _ Action.both Action.mono _ t)
  apply (hornTest _).mp
  intro m n j a b e
  let i := hornMap m n j
  let y : Hom (Double.prod (rectangle m (n+1)) intervalObject) unitObject.{u+1} := ⟨fun _ => ⟨()⟩,fun _ _ _ => rfl⟩
  let r : Sec (terminalMap Categories.codes.{u})
      (y.comp (base _ Action.both)) :=
    ⟨prescribe b,rfl⟩
  have h : (Extension.display Action.both (terminalMap Categories.codes)).comp a =
      (Extension.name (i := Action.both) (a := y) r).comp i := by
    rw [← Extension.name_pull]
    exact (Extension.classify _).mpr ⟨rfl,(solves a (b.comp i)).mp e⟩
  obtain ⟨z,hz,ez⟩ := s m n j a _ h
  exact ⟨z,hz,(solves z b).mpr ((Extension.classify _).mp ez).2⟩


def fixed (a b : Val category.{u}) : Fam empty.{u+1} :=
  ⟨⟨_, _, pi, arrow_fib⟩,pair a.map b.map⟩

end Interval
end
end RSTT.CategoryUniverse
