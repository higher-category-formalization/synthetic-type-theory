import TriangulatedModel.TruncationRestriction
import TriangulatedModel.BinaryBinders
import TriangulatedModel.FiberMap

/-!
# The variable map into the support and the variable motive

Every candidate map over the base into the support is equal to
the canonical map. This also holds after extending the context
by the proof of propositionality and by the motive.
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


namespace Truncation
open Universe

open HomotopyPushout HomotopyPushout.Section HomotopyPushout.Substitution Universe.Split
namespace Rule
variable {B : Cubes.{u+1}} (A : Over B) [Fibration A.hom]


abbrev T := Over.mk (inclusion A.hom)

instance : Fibration (T A).hom := inferInstanceAs (Fibration (inclusion A.hom))
instance : Mono (T A).hom := inferInstanceAs (Mono (inclusion A.hom))

def unit : A ⟶ T A := Over.homMk (inc A.hom) (inc_inclusion A.hom)

instance : Epi (unit A).left := inferInstanceAs (Epi (inc A.hom))

omit [Fibration A.hom] in
theorem small : IsSmall (T A).hom := by
  intro j y
  apply small_of_injective.{u} (f := fun _ => ())
  intro a b _
  apply Subtype.ext
  have w : Mono (((T A).hom.app j.1).app j.2) := inferInstance
  exact (mono_iff_injective _).mp w (a.2.trans b.2.symm)

omit [Fibration A.hom] in
theorem unit_unique (K : Over B) (i : arg K A ⟶ arg K (T A)) :
    i = arrow K (unit A) := by
  have : Mono (arg K (T A)).hom :=
    (IsPullback.of_hasPullback K.hom (T A).hom).flip.mono_snd_of_mono
  apply Over.OverMorphism.ext
  apply (cancel_mono (arg K (T A)).hom).mp
  rw [Over.w,Over.w]

omit [Fibration A.hom] in
theorem cover (K : Over B) (i : arg K A ⟶ arg K (T A)) : Epi i.left := by
  rw [unit_unique A K i]
  exact epi_of_pullback (act_square (unit A) K)

abbrev L := Binary.Rule.mapsType A (T A)
abbrev P := Context.FiberMap.family (mere (T A).hom) (L A).projection

def D : Context.Family (P A).total :=
  ⟨⟨_,_,(Motive.names (T A)).hom,Motive.names_fib (T A)⟩,
    (P A).projection ≫ (L A).projection⟩

abbrev base : Over B := Over.mk ((D A).projection ≫ (P A).projection ≫ (L A).projection)

def inclusionVar : base A ⟶ maps A (T A) :=
  Over.homMk ((D A).projection ≫ (P A).projection ≫ (L A).coord) (by
    have h : (L A).coord ≫ (maps A (T A)).hom = (L A).projection :=
      (L A).square.w.trans (Category.comp_id _)
    rw [Category.assoc,Category.assoc,h];rfl)

def motiveVar : base A ⟶ Motive.names (T A) :=
  Over.homMk (D A).coord (D A).square.w

abbrev left := arg (base A) A
abbrev right := arg (base A) (T A)
instance : Fibration (left A).hom := arg_fib (base A) A
instance : Fibration (right A).hom := arg_fib (base A) (T A)

abbrev i := Binary.useMap (inclusionVar A)
instance : Epi (i A).left := cover A (base A) (i A)

abbrev motiveName := changeBase (motiveVar A) (T A) ≫ Motive.universal (T A)
abbrev M : Over (right A).left := Over.mk (pullback.fst (motiveName A) Universe.generic)
instance : Fibration (M A).hom := Maps.first_fib _

theorem motive_code : HasCode (M A).hom :=
  ⟨motiveName A,pullback.snd _ _,(IsPullback.of_hasPullback _ _).flip⟩

abbrev premise := allSections (X := right A) (mere (M A).hom)
abbrev restriction := restrict (i A) (M A)
def conclusion : Over (base A).left := Over.mk (Fibers.proof (restriction A))

instance premise_fib : Fibration (premise A).hom := Products.fibration _ _
instance conclusion_fib : Fibration (conclusion A).hom := by
  have : Fibration (allSections (X := right A) (M A)).hom := Products.fibration _ _
  have : Fibration (atMap (i A) (M A)).hom :=
    atMap_fibration (i A) (M A) (HomotopyPushout.sharp (left A))
  exact Fibers.proof_fibration (restriction A)

theorem exists_witness : ∃ w, w ≫ (conclusion A).hom = (premise A).hom :=
  along_epi (i A) (M A) (𝟙 _)

def solution : premise A ⟶ conclusion A :=
  Over.homMk (exists_witness A).choose (exists_witness A).choose_spec

end Rule
end Truncation
end RSTT.Triangulated
