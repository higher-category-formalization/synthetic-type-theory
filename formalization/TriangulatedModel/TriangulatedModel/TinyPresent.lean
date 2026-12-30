import TriangulatedModel.TinyWitness

/-!
# Presenting both arguments of the tiny comparison

Before taking the flat boxes, the two displays in the generic
pair of names are genuine split function families. The second one
uses an interval power. The two occurrences of the counit agree
after weakening the first parameter.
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

namespace Context.A8
open Crisp Universe.Split
variable {Γ Δ : Cubes.{u+1}}


abbrev paired := constant.obj Generic.pairs.{u}

def fromIso {X : Cubes.{u}} {A : Family X} {S T : Over X} (t : Presents A T) (e : S ≅ T) :
    Presents A S := by
  have := (Over.forget _).map_isIso e.hom
  have w : IsPullback e.hom.left S.hom T.hom (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨(Over.w _).trans (Category.comp_id _).symm⟩
  refine ⟨e.hom.left ≫ t.coord,?_⟩
  have r := w.paste_horiz t.square
  rw [Category.id_comp] at r
  exact r

abbrev first := received.{u}.pull (constant.map Generic.first)
abbrev second := received.{u}.pull (constant.map Generic.second)
abbrev firstRep : Family paired.{u} := ⟨display,constant.map Generic.first⟩

def firstAt : Presents first.{u} Generic.A := ⟨_,Generic.first_variable⟩
def secondAt : Presents second.{u} Generic.D := ⟨_,Generic.second_variable⟩

def repAt : Presents firstRep.{u} ((R 1).obj Generic.A) := ⟨_,Generic.pulled 1⟩

def powerAt : Presents (pow second.{u}) ((P 1).obj Generic.D) :=
  fromIso ((intervalAt _).function secondAt) (Crisp.powerIso.app Generic.D)

def presentSource : Presents (arrow second.{u} firstRep) source :=
  secondAt.function repAt

def presentTarget : Presents (arrow (pow second.{u}) first) target :=
  powerAt.function firstAt

abbrev atPair := presentSource.{u}.term presentTarget before

theorem atPair_beta :
    presentSource.{u}.toTotal.hom ≫ ((arrow second firstRep).body _ atPair).val =
      before.left ≫ presentTarget.coord :=
  Presents.term_beta _ _ _

theorem via_counit :
    (Tiny.P 1).map (Generic.liftR.{u} 1) ≫ (Crisp.powerIso.hom.app rep).left ≫
      presentsPower.toTotal.hom ≫ ((pow representative).body _ counit).val =
      (ε 1 Generic.A).left ≫ firstAt.coord := by
  rw [counit_beta,← Category.assoc (Crisp.powerIso.hom.app rep).left]
  have e : (Crisp.powerIso.hom.app rep.{u}).left ≫ (Crisp.evaluate input).left = (ε 1 input).left :=
    congrArg (fun f => Over.Hom.left f) (Crisp.powerIso.hom_inv_id_app_assoc _ _)
  rw [e,← Category.assoc,Generic.pulled_counit,Category.assoc]
  rfl

end Context.A8
end RSTT.Triangulated
