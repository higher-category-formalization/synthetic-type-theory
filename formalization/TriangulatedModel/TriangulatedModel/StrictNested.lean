import TriangulatedModel.StrictLet

/-!
# A second introduction under an already flat annotation

The two successive transposes of the name agree with its
single transpose after the comparison of right adjoints.
This includes the case of a previously locked context.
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

namespace World

variable (G : World.{u})

theorem twice :
    multiply.inv.app G.obj ≫ L.map G.compare.hom ≫ G.lock.compare.hom = G.compare.hom := by
  have h : multiply.inv.app G.obj = η.app (L.obj G.obj) := by
    apply (cancel_mono (multiply.hom.app G.obj)).mp
    rw [Iso.inv_hom_id_app,left_unit];rfl
  rw [h,← Category.assoc,← η.naturality,Category.assoc]
  exact (congrArg (G.compare.hom ≫ ·) G.unit_locked).trans (Category.comp_id _)

theorem name_twice {B : Cubes.{u}} (x : G.lock.obj ⟶ B) :
    G.name x = G.name (G.lock.name x) ≫ (compose .flat .flat).hom.app B := by
  rw [name,name,name,← Adjunction.homEquiv_naturality_left,
    ← transpose_comp .flat .flat]
  apply congrArg ((adj .flat).homEquiv _ _)
  exact (G.twice |> fun e => (congrArg (· ≫ x) e).symm.trans (by simp only [Category.assoc]))

open RowProducts
variable (A : Fam G.lock) (R : G.Factor A)

abbrev nestedBase := Over.mk (G.name (G.lock.name A.name))
abbrev input := Modal.over (read .flat) (Locked.argument .flat A.d)
abbrev step : G.input A ⟶ Locked.argument .flat (Locked.boxed .flat A.d R) :=
  Modal.step (read .flat) R.i
abbrev nested := (tensor (G.input A)).obj (G.nestedBase A)
abbrev fst : G.nested A ⟶ G.obj := pullback.fst _ _
abbrev snd : G.nested A ⟶ (read .flat).obj ((read .flat).obj A.d.E) := pullback.snd _ _
abbrev coord := Locked.coord .flat (G.opened A)
abbrev enter : G.nested A ⟶ (G.scope (G.lock.boxTy A R)).obj :=
  (inclusion (G.step A R)).app (G.nestedBase A)

theorem input_over :
    G.snd A ≫ (read .flat).map ((read .flat).map A.d.p) =
      G.fst A ≫ G.name (G.lock.name A.name) := pullback.condition.symm

def combine : G.nested A ⟶ (G.scope A).obj :=
  pullback.lift (G.fst A) (G.snd A ≫ (compose .flat .flat).hom.app A.d.E) (by
    change _ ≫ G.name A.name = _ ≫ (read .flat).map A.d.p
    rw [name_twice G A.name,Category.assoc (G.snd A)]
    erw [← (compose .flat .flat).hom.naturality A.d.p]
    change _ = G.snd A ≫ (read .flat).map ((read .flat).map A.d.p) ≫ _
    rw [← Category.assoc (G.snd A),input_over,Category.assoc])

def separate : (G.scope A).obj ⟶ G.nested A :=
  pullback.lift (G.pop A) (G.coord A ≫ (compose .flat .flat).inv.app A.d.E) (by
    change _ ≫ G.name (G.lock.name A.name) = _ ≫ (read .flat ⋙ read .flat).map A.d.p
    rw [Category.assoc (G.coord A),← (compose .flat .flat).inv.naturality,← Category.assoc]
    have e : G.coord A ≫ (read .flat).map A.d.p = G.pop A ≫ G.name A.name :=
      (Locked.square .flat (G.opened A)).w
    change _ = (G.coord A ≫ (read .flat).map A.d.p) ≫ (compose .flat .flat).inv.app A.d.V
    rw [e,name_twice G A.name,Category.assoc,Category.assoc,Iso.hom_inv_id_app]
    exact congrArg (G.pop A ≫ ·) (Category.comp_id _).symm)

@[reassoc] theorem combine_first : G.combine A ≫ G.pop A = G.fst A :=
  pullback.lift_fst _ _ _
@[reassoc] theorem combine_second :
    G.combine A ≫ G.coord A = G.snd A ≫ (compose .flat .flat).hom.app A.d.E :=
  pullback.lift_snd _ _ _
@[reassoc] theorem separate_fst : G.separate A ≫ G.fst A = G.pop A :=
  pullback.lift_fst _ _ _
@[reassoc] theorem separate_snd :
    G.separate A ≫ G.snd A = G.coord A ≫ (compose .flat .flat).inv.app A.d.E :=
  pullback.lift_snd _ _ _

@[reassoc] theorem combine_separate : G.combine A ≫ G.separate A = 𝟙 _ := by
  apply pullback.hom_ext
  · change _ ≫ G.fst A = _
    rw [Category.assoc,separate_fst,combine_first,Category.id_comp]
  · change _ ≫ G.snd A = _
    rw [Category.assoc,separate_snd,combine_second_assoc,Iso.hom_inv_id_app]
    exact (Category.comp_id (G.snd A)).trans (Category.id_comp _).symm

@[reassoc] theorem separate_combine : G.separate A ≫ G.combine A = 𝟙 _ := by
  apply pullback.hom_ext
  · change _ ≫ G.pop A = _
    rw [Category.assoc,combine_first,separate_fst,Category.id_comp];rfl
  · change _ ≫ G.coord A = _
    rw [Category.assoc,combine_second,separate_snd_assoc,Iso.inv_hom_id_app]
    exact (Category.comp_id (G.coord A)).trans (Category.id_comp _).symm

end World
end StrictFlat
end Context
end RSTT.Triangulated
