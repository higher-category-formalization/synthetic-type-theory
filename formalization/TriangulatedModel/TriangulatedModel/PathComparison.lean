import TriangulatedModel.IdentityWitness
import TriangulatedModel.ContextUniverse

/-!
# Univalence for the comparison computed by the split based eliminator

Use the generic point of the universe as the starting point. The
branch is the identity function with its explicit fiber contractions.
The proof of equivalence uses the trivial target projection, so it
does not require comparing different lifting operations for J.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory


namespace Ua
open Universe
abbrev A := universeType U.{u}
abbrev a : A.{u}.Value := code (𝟙 _)
abbrev scope := (A.{u}.dependent a).total
abbrev path : scope.{u} ⟶ Diagonal.paths U := (A.dependent a).coord
abbrev home : scope.{u} ⟶ U := A.drop a

theorem path_square :
    IsPullback path.{u} home (Contracts.src (terminal.from U)) (𝟙 _) :=
  A.dep_square a

def read : Diagonal.paths U.{u} ⟶ scope :=
  path_square.lift (𝟙 _) (Contracts.src _) (by rw [Category.id_comp,Category.comp_id])

@[reassoc] theorem read_path : read.{u} ≫ path = 𝟙 _ := path_square.lift_fst _ _ _

theorem path_read : path.{u} ≫ read = 𝟙 _ := by
  have k : read.{u} ≫ home = Contracts.src (terminal.from U) := path_square.lift_snd _ _ _
  apply path_square.hom_ext
  · rw [Category.assoc,read_path,Category.comp_id,Category.id_comp]
  · rw [Category.assoc,k,path_square.w,Category.comp_id,Category.id_comp]

@[reassoc] theorem refl_path : A.{u}.atRefl a ≫ path = Diagonal.refl U := by
  have e : A.{u}.atRefl a ≫ path = 𝟙 U ≫ Diagonal.refl U := A.double_coord a _ _
  exact e.trans (Category.id_comp _)

theorem refl_read : Diagonal.refl U.{u} ≫ read = A.atRefl a := by
  rw [← refl_path,Category.assoc,path_read,Category.comp_id]

def equivDisplay : Display.{u+1} := ⟨_,_,Equivalences.display.{u},Equivalences.display_fibration⟩

def motive : Family scope.{u} := ⟨equivDisplay,path ≫ Diagonal.endpoints U⟩

def branch : (motive.{u}.pull (A.atRefl a)).Value :=
  ⟨identityProof,by
    change identityProof ≫ Equivalences.display = A.atRefl a ≫ path ≫ Diagonal.endpoints U
    rw [identity_over,← Category.assoc,refl_path,Diagonal.refl_endpoints]⟩

def openMap : motive.{u}.Value := A.basedJ a motive branch

theorem openMap_beta : substitute openMap.{u} (A.atRefl a) = branch :=
  A.basedJ_beta a motive branch

theorem read_over :
    (read.{u} ≫ openMap.val) ≫ Equivalences.display = Diagonal.endpoints U := by
  have h : openMap.{u}.val ≫ Equivalences.display = path ≫ Diagonal.endpoints U := openMap.2
  rw [Category.assoc,h,← Category.assoc,read_path,Category.id_comp]

def canonical : Over.mk (Diagonal.endpoints U.{u}) ⟶ Over.mk Equivalences.display :=
  Over.homMk (read ≫ openMap.val) read_over

theorem beta : Diagonal.refl U.{u} ≫ canonical.left = identityProof := by
  change Diagonal.refl U ≫ read ≫ openMap.val = _
  rw [← Category.assoc,refl_read]
  exact congrArg Subtype.val openMap_beta

theorem beta_map :
    Diagonal.refl U.{u} ≫ canonical.left ≫ Equivalences.witness = Maps.name := by
  rw [← Category.assoc,beta,identity_map]

theorem weak : WeakEquivalence canonical.{u}.left := by
  have : WeakEquivalence (Equivalences.display.{u} ≫ Maps.right) :=
    (weakEquivalence_iff _).mpr Equivalences.target_trivial.2
  have : Fibration (terminal.from U.{u}) := Universe.fibrant
  have : WeakEquivalence (Diagonal.refl U.{u}) :=
    (weakEquivalence_iff _).mpr (Identity.refl_trivial _).2
  have : WeakEquivalence identityProof.{u} :=
    weakEquivalence_of_postcomp_of_fac
      (show identityProof ≫ Equivalences.display ≫ Maps.right = 𝟙 _ by
        rw [← Category.assoc,identity_over]
        exact prod.lift_snd _ _)
  exact weakEquivalence_of_precomp_of_fac beta

private theorem paths : Fibration (Over.mk (Diagonal.endpoints U.{u})).hom :=
  Equivalences.path_fibration
private theorem equivFib : Fibration (Over.mk Equivalences.display.{u}).hom :=
  Equivalences.display_fibration

theorem univalent {X : Cubes.{u+1}} (x : X ⟶ Maps.pair.{u}) :
    ∃ v : X ⟶ Fibers.isEquiv canonical, v ≫ Fibers.proof canonical = x := by
  exact (@Fibers.detects _ _ _ _ canonical paths equivFib x).mpr (@Fibers.total _ _ _ _ paths equivFib x canonical weak)

theorem witnesses {X : Cubes.{u+1}} (x : X ⟶ Maps.pair.{u}) :
    trivialFibrations _ (pullback.fst x (Fibers.proof canonical)) := by
  exact @Fibers.unique _ _ _ _ canonical paths equivFib x (@Fibers.total _ _ _ _ paths equivFib x canonical weak)

def uaDisplay : Display.{u+1} := by
  exact ⟨_,_,Fibers.proof canonical.{u},@Fibers.proof_fibration _ _ _ canonical paths equivFib⟩

end Ua
end RSTT.Triangulated.Context
