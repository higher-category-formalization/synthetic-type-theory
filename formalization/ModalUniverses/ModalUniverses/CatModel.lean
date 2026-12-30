import ModalUniverses.YonedaReading
import ModalUniverses.Absolute
import HigherToposTheory.Chapter3.CatInfinity
import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveFibrant
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveRowZero

/-! The complete Segal space of small categories in the split model,
including its interpreted Rezk predicate and exact size change. -/
open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.Categories
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Transfer.Reedy RSTT.Simplicial.Families RSTT.Simplicial.Split
open RSTT.RezkComparison RSTT.Simplicial.Split.Classified
open RSTT.Simplicial.Split.External.Native
open Lock Rules OpenCodes.Geometry
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5400

abbrev nerve (A : SSet.{u}) := dataOf (coherentNerve.obj A)
abbrev codes := nerve catInfinity.{u}

theorem complete (A : SSet.{u}) [A.Quasicategory] :
    IsCompleteSegalSpaceSpec (Reedy.obj (nerve A)) := by
  unfold nerve
  rw [presented]
  exact coherentNerve_completeSegal_conditions_of_quasicategory A

theorem fibrant (A : SSet.{u}) [A.Quasicategory] :
    IsReedyFibrant (Reedy.obj (nerve A)) := by
  unfold nerve
  rw [presented]
  exact coherentNerve_isReedyFibrant_of_quasicategory _

def category : Fam empty.{u+1} := CodesModel.closed codes (fibrant _)
local instance (A : SmallQuasicategory.{u}) : A.1.Quasicategory := A.2

def decode (a : catInfinity.{u} _⦋0⦌) : Fam empty.{u} :=
  CodesModel.closed (nerve (catInfinity.vertexEquiv a).1) (fibrant _)

theorem rezk :
    Nonempty (interpretation (fibrant catInfinity.{u}) (Internal.rezkForm baseForm)).Value :=
  (rezk_iff _).mpr (complete _)

theorem rezk_decode (a : catInfinity.{u} _⦋0⦌) :
    Nonempty (interpretation (fibrant (catInfinity.vertexEquiv a).1)
      (Internal.rezkForm baseForm)).Value :=
  (rezk_iff _).mpr (complete _)

def row (A : SSet.{u}) : rowZero.obj (Reedy.obj (nerve A)) ≅ A :=
  rowZero.mapIso (present (coherentNerve.obj A)) ≪≫ coherentNerveCompRowZeroIso.app A

def rowVertices (A : SSet.{u}) : Vertex (Reedy.obj (nerve A)) ≃ A _⦋0⦌ :=
  (row A).app (op ⦋0⦌) |>.toEquiv

def points : Vertex (Reedy.obj codes.{u}) ≃ SmallQuasicategory.{u} :=
  (rowVertices catInfinity).trans catInfinity.vertexEquiv

/-- Global sections really are small categories. All arrows of the
rectangle, in both directions, restrict the same section. -/
def globalPoint (X : Double.{u}) (h : IsReedyFibrant (Reedy.obj X)) :
    Val (CodesModel.closed X h) ≃ X.level 0 0 where
  toFun s := s.map.app (m:=0) (n:=0) ⟨()⟩
  invFun a := ⟨⟨fun _ => X.pull (Geometric.constAt 0) (Geometric.constAt 0) a,
    fun i j _ => (X.comp (Geometric.constAt 0) (Geometric.constAt 0) i j a).symm⟩,rfl⟩
  left_inv s := Sec.ext (Hom.ext fun z =>
    (s.map.nat (Geometric.constAt 0) (Geometric.constAt 0) ⟨()⟩).symm)
  right_inv a := by
    have e : (Geometric.constAt (m:=0) (d:=0) 0) = Transfer.Arrow.id 0 :=
      Transfer.Arrow.ext fun i => (Fin.eq_zero i).symm
    change X.pull (Geometric.constAt 0) (Geometric.constAt 0) a = a
    rw [e,X.id]

def global (A : SSet.{u}) [A.Quasicategory] :
    Val (CodesModel.closed (nerve A) (fibrant A)) ≃ A _⦋0⦌ :=
  (globalPoint (nerve A) (fibrant A)).trans (rowVertices A)

def named : Val category.{u} ≃ SmallQuasicategory.{u} :=
  (global catInfinity).trans catInfinity.vertexEquiv

def El (a : Val category.{u}) : Fam empty.{u} := decode (global catInfinity a)

theorem terminalFib (A : SSet.{u}) [A.Quasicategory] : Fib (terminalMap (nerve A)) :=
  (CodesModel.closed _ (fibrant A)).d.ok

open RSTT.FlatComparison
def flatToCore (A : SSet.{u}) [A.Quasicategory] :
    rowZero.obj (Reedy.obj (resolution (nerve A) (terminalFib A)).total) ⟶
      SSet.equivalenceCoreFunctor.obj A :=
  coreLift (ResolvedCore.space _) (Reedy.map (actual (nerve A) (terminalFib A))) ≫
    SSet.equivalenceCoreFunctor.map (row A).hom

theorem flatToCore_weak (A : SSet.{u}) [A.Quasicategory] :
    simplicialGeometricWeakEquivalences (flatToCore A) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _ (actual_core _ _ (complete A))
    (simplicialGeometricWeakEquivalences.of_isIso _)

end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.Categories
