import HornLifts.Preserving.Product

/-! Diagram vertices selected by the preservation test. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts.Diagrams
open Higher MarkedSSet
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1400
set_option maxHeartbeats 145000

variable {B X Y Z K : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {r : Z ⟶ B}

open MonoidalClosed

variable (B : SSet.{u}) (L : SSet.{u+1})

abbrev unrestrictedCore :=
  (equivalenceCore ((ihom L).obj (unrestricted B))).toSSet

abbrev preservingCore :=
  (equivalenceCore ((ihom L).obj (preserving B))).toSSet

def coreInclusion : preservingCore B L ⟶ unrestrictedCore B L :=
  equivalenceCoreMap ((ihom L).map (wide B))

theorem coreInclusion_ι :
    coreInclusion B L ≫ (equivalenceCore ((ihom L).obj (unrestricted B))).ι =
    (equivalenceCore ((ihom L).obj (preserving B))).ι ≫ (ihom L).map (wide B) :=
  equivalenceCoreMap_ι _

instance coreInclusion_mono : Mono (coreInclusion B L) where
  right_cancellation {Z} f g h := by
    apply (cancel_mono (equivalenceCore ((ihom L).obj (preserving B))).ι).mp
    apply (cancel_mono ((ihom L).map (wide B))).mp
    rw [Category.assoc, Category.assoc, ← coreInclusion_ι,← Category.assoc,h,Category.assoc]

def diagramOf (v : (unrestrictedCore B L) _⦋0⦌) : L ⟶ unrestricted B :=
  lift (𝟙 L) (SSet.const v) ≫ uncurry (equivalenceCore ((ihom L).obj (unrestricted B))).ι

/-- The condition is imposed on each individual L-shaped diagram. -/
def Selected (v : (unrestrictedCore B L) _⦋0⦌) : Prop :=
  ∀ e : Δ[1] ⟶ L, NerveEdgeSatisfies Carries (e ≫ diagramOf B L v ≫ fullInclusion B)

def selected : (unrestrictedCore B L).Subcomplex := vertexSpannedSubcomplex (Selected B L)

end RSTT.Grothendieck.HornLifts.Diagrams
