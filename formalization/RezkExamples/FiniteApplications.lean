import FiniteDiagrams
import ClassifyingDiagram
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveRowZero

/-! Finite bi-inverse diagrams on ordinary categories. The zero row
detects the difference between completeness and discreteness. -/

open CategoryTheory LeanFormalizations.CompleteSegalSpaces
open RSTT.RezkComparison
open RSTT.Simplicial.Transfer.Reedy (dataOf obj map present trivial_iso)
open RSTT.Simplicial.Split.Parameter.Pasting

namespace RSTT.ClassifyingDiagram.FiniteApplication
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 170000
set_option maxRecDepth 4096

variable (C : Type u) [SmallCategory C]

/-- Compare the two presentations before applying an ambient geometric test. -/
def presentRestriction {K L : SSet.{u}} (i : K ⟶ L) :
    CategoryTheory.Arrow.mk (Ambient.restrict (obj (dataOf (diagram C))) i) ≅
      CategoryTheory.Arrow.mk (Ambient.restrict (diagram C) i) :=
  let e := present (diagram C)
  CategoryTheory.Arrow.isoMk ((ihom _).mapIso e) ((ihom _).mapIso e)
    ((MonoidalClosed.pre (verticallyDiscrete.map i)).naturality e.hom)

/-- A concrete trivial fibration with source the power representing the two triangles. -/
theorem finite : IsReedyTrivialFibration (map (Finite.source (dataOf (diagram C)))) :=
  (trivial_iso (Finite.sourceIso _ ≪≫ presentRestriction C Weight.source)).mpr
    ((finite_source (complete C).1).mp (complete C).2)

def row : (rowZero.obj (diagram C)).HomotopyCategory ≌ C :=
  let i := SSet.hoFunctor.mapIso (coherentNerveCompRowZeroIso.app (nerve C)) ≪≫
    nerveFunctorCompHoFunctorIso.app (Cat.of C)
  CategoryTheory.Equivalence.mk i.hom.toFunctor i.inv.toFunctor
    (eqToIso (congrArg Cat.Hom.toFunctor i.hom_inv_id).symm)
    (eqToIso (congrArg Cat.Hom.toFunctor i.inv_hom_id))

/-- The comparison keeps all vertical changes by isomorphism in the diagram. -/
theorem criterion : Groupoidal.DiscreteTest (diagram C) ↔ IsGroupoid C := by
  rw [Groupoidal.theorem1010 (complete C).1.1]
  constructor
  · rintro ⟨_,h⟩
    exact isGroupoid_of_reflects_iso (row C).inverse
  · intro h
    exact ⟨complete C,isGroupoid_of_reflects_iso (row C).functor⟩

theorem first :
    IsReedyTrivialFibration (map (Finite.first (dataOf (diagram C)))) ↔ IsGroupoid C :=
  (trivial_iso (Finite.firstIso _ ≪≫ presentRestriction C Weight.src)).trans (criterion C)

theorem edge :
    IsReedyTrivialFibration (map (Finite.edge (dataOf (diagram C)))) ↔ IsGroupoid C := by
  constructor
  · intro h
    apply (first C).mp
    apply Groupoidal.cancel h
    change IsReedyTrivialFibration (map ((Finite.first _).comp (Finite.edge _)))
    rw [Finite.source_edge]
    exact finite C
  · intro h
    exact (trivial_iso (Finite.edgeIso _ ≪≫ presentRestriction C Weight.edge)).mpr
      (Groupoidal.edgeAmbient (complete C)
        (Groupoidal.rowKan (complete C).1.1 ((criterion C).mpr h)))

theorem groupoid (G : Type u) [Groupoid.{u} G] :
    Groupoidal.DiscreteTest (diagram G) := (criterion G).mpr inferInstance

open RSTT.Simplicial.Transfer.FinStar

theorem notGroupoid : ¬ IsGroupoid Pointed.Size := by
  intro h
  let f : (⟨2⟩ : Pointed.Size) ⟶ ⟨1⟩ := fold
  have cancel : (1 : V 2) = 2 := by
    have a := congrArg (fun g : Based 2 2 => g.act 1) (IsIso.hom_inv_id f)
    have b := congrArg (fun g : Based 2 2 => g.act 2) (IsIso.hom_inv_id f)
    exact a.symm.trans b
  exact (by decide : (1 : V 2) ≠ 2) cancel

theorem skeleton : ¬ Groupoidal.DiscreteTest (diagram Pointed.Size) :=
  fun h => notGroupoid ((criterion _).mp h)

theorem allPointed : ¬ Groupoidal.DiscreteTest (diagram Pointed.All) := by
  intro h
  have := (criterion Pointed.All).mp h
  exact notGroupoid (isGroupoid_of_reflects_iso Pointed.equivalence.functor)

theorem finiteSkeleton :
    IsReedyTrivialFibration (map (Finite.source (dataOf (diagram Pointed.Size)))) :=
  finite _

theorem finiteAll :
    IsReedyTrivialFibration (map (Finite.source (dataOf (diagram Pointed.All)))) :=
  finite _

end
end RSTT.ClassifyingDiagram.FiniteApplication
