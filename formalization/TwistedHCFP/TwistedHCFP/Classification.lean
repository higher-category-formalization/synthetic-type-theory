import TwistedTransfer.Restrict
import HigherToposTheory.Chapter4.WeakExponentialLimit.TwistedYonedaClassification

/-! The external geometric comparison is isolated in this module. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial

namespace RSTT.TwistedTransfer
open Simplicial.SpaceBridge
open Simplicial.Split Simplicial.Split.Representable
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
open YonedaBridge

theorem classifiedByHom (A : SSet.{u}) [A.Quasicategory] : Classified A :=
  WeakExponentialLimit.twistedProjection_classifiedByPrintedYoneda A

theorem homAgreement (A : SSet.{u}) [A.Quasicategory] :
    AreHomotopic (hom A) (homDiagram A) := identify (classifiedByHom A)

theorem representable {X : BisimplicialSet.{u}} (hx : IsCompleteSegalSpaceSpec X)
    (a : Vertex X) :
    Rel (Pair.overBase a) ((Over.pullback (Fixed.atObject (Pair.opVertex a))).obj
      (familyOver (Pair.Q X).op)) := by
  let := Pair.opCategory hx
  exact restrictCSS hx (classifiedByHom _) a

end
end RSTT.TwistedTransfer
