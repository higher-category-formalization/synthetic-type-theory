import TriangulatedModel.UnaryWitness

/-!
# Substitution in the unary comparison site

All coordinates are split projections. We compute the data
extracted from a packed input and the effect of arbitrary
changes of base on the two families in the locality predicate.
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


namespace Context
open ModeAction
namespace StrictFlat

namespace Unary
open Universe.Split


open A2 A2.Phoa
variable {X Y : Cubes.{u+1}}

def input (f : (fn X).Value) (i : X ⟶ interval) (a : (SimplicialUniverse.type X).Value) :
    (site X).Value :=
  Phoa.pack f (Phoa.pack (A2.value i) a)

theorem snd_pack {A B : Family X} (s : A.Value) (t : B.Value) :
    second A B (Phoa.pack s t) = t := Subtype.ext (A.pack_result _ _ _)

section
variable (f : (fn X).Value) (i : X ⟶ interval) (a : (SimplicialUniverse.type X).Value)

theorem map_input : mapAt (input f i a) = f := by
  unfold mapAt input Phoa.pack
  rw [Family.first_beta]

theorem index_input : indexAt (input f i a) = i := by
  unfold indexAt dataAt input
  rw [snd_pack]
  unfold Phoa.pack
  rw [Family.first_beta]
  rfl

theorem code_input : codeAt (input f i a) = a := by
  unfold codeAt dataAt input
  rw [snd_pack,snd_pack]

theorem predicate_input :
    predicate (input f i a) = localType f i (SimplicialUniverse.decodeTerm a) := by
  unfold predicate modelAt
  rw [code_input,map_input,index_input]

end

variable (z : (site X).Value) (p : Y ⟶ X)

def along : (site Y).Value :=
  ⟨p ≫ z.val,by
    change (p ≫ z.val) ≫ (site X).d.p = _
    rw [Category.assoc,z.2]
    exact eq_of_heq (Family.mk.inj (site_pull p)).2.symm⟩

theorem map_along : mapAt (along z p) = Phoa.change (mapAt z) p :=
  Subtype.ext (Category.assoc _ _ _)

theorem data_along : (dataAt (along z p)).val = p ≫ (dataAt z).val :=
  Category.assoc _ _ _

theorem index_along : indexAt (along z p) = p ≫ indexAt z := by
  let k := Display.output axis (SimplicialUniverse.type X).d ≫
    Display.coord axis (SimplicialUniverse.type X).d
  change (dataAt (along z p)).val ≫ k = p ≫ (dataAt z).val ≫ k
  rw [data_along,Category.assoc]

theorem code_along : codeAt (along z p) = SimplicialUniverse.change (codeAt z) p := by
  let k := Display.result axis (SimplicialUniverse.type X).d
  apply Subtype.ext
  change (dataAt (along z p)).val ≫ k = p ≫ (dataAt z).val ≫ k
  rw [data_along,Category.assoc]

abbrev condition := both (mapAt z) (indexAt z)

theorem condition_along : condition (along z p) = (condition z).pull p := by
  unfold condition
  rw [map_along,index_along,both_pull]

theorem model_along : modelAt (along z p) = (modelAt z).pull p := by
  unfold modelAt
  rw [code_along,SimplicialUniverse.decode_pull]

end Unary
end StrictFlat
end Context
end RSTT.Triangulated
