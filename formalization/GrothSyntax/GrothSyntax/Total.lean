import CovariantTransfer.Context
import DirectedUniverse.Fibrant

/-! The total type of the universal family, over arbitrary probes. -/
namespace RSTT.Simplicial.Split.Groth
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal External
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

/-- Interpret the two symbols by the classifier and its generic projection. -/
def universeInput : Input.{u+1} :=
  ⟨_, _, DirectedUniverse.fibrant, DirectedUniverse.pointed, DirectedUniverse.generic_left.1⟩

theorem universeLegal {W : Double.{u+1}} (g : Hom W terminal) :
    Legal (@universeInput.model.table) ctx
      (universeInput.env DirectedUniverse.generic_left g) :=
  universeInput.legal DirectedUniverse.generic_left g

abbrev sumTy := Ty.sigma carrier coeff
def sumForm : IsType ground .nil sumTy := .sigmaF carrierForm coeffForm
def projForm : HasType ground (.snoc .nil sumTy) (.fst (.var 0)) (carrier.sub TSub.shift) :=
  .fst sumForm.newest

variable (I : Input.{u}) {W V : Double.{u}}

abbrev fiberOn (W : Double.{u}) := I.atMap (I.baseTy W).newest.point
abbrev total (W : Double.{u}) := (I.baseTy W).sigma (fiberOn I W)

theorem name (W : Double.{u}) :
    Named (@I.model.table) (emptyAt W) sumTy (total I W) :=
  .sigma (I.baseName _ _ _ WF.nil)
    (I.familyName _ _ _ WF.nil ⟨(I.baseTy W).newest.point,rfl⟩ (.var _ 0))

/-- This identifies the chosen type as well as the graph reading. -/
theorem chosen :
    (I.model.typeAt (Descent.Coordinates.family (.nil WF.nil : WFContext ground .nil)
      sumForm)).pull Free.empty = total I terminal := by
  let c := Descent.Coordinates.family (.nil WF.nil : WFContext ground .nil) sumForm
  have e : (I.model.env (Descent.Coordinates.fiber (.nil WF.nil : WFContext ground .nil))).pull
      Free.empty = emptyAt terminal := by
    apply congrArg (Open.Env.mk _)
    funext i
    exact Fin.elim0 i
  exact (e ▸ External.name_pull (M := I.model) WF.nil (I.model.typeName c) Free.empty :
    Named (@I.model.table) (emptyAt terminal) sumTy ((I.model.typeAt c).pull Free.empty)).agree
      (name I _) WF.nil sumForm

def pack (z : Hom W I.E) : (total I W).Value :=
  tuple (b := (fiberOn I W).name) ⟨I.p.comp z,rfl⟩ ⟨z,rfl⟩

def unpack (s : (total I W).Value) : Hom W I.E :=
  (second (b := (fiberOn I W).name) s).map

theorem proj (s : (total I W).Value) :
    I.p.comp (unpack I s) = (first (b := (fiberOn I W).name) s).map :=
  (second (b := (fiberOn I W).name) s).lies

/-- The dependent pair has *all* generalized points of E. -/
def points (W : Double.{u}) : (total I W).Value ≃ Hom W I.E where
  toFun := unpack I
  invFun := pack I
  left_inv s := by
    refine Eq.trans ?_ (sumEta (b := (fiberOn I W).name) s)
    apply Sec.ext
    apply Hom.ext
    intro m n x
    exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl (Hom.at (proj I s) x))) rfl)
  right_inv _ := rfl

theorem natural (s : (total I W).Value) (g : Hom V W) :
    points I V (Naturality.sigmaPull (I.baseTy W) (fiberOn I W) s g) =
      (points I W s).comp g := rfl

def input (z : Hom W I.E) :=
  supply (T := total I W) (emptyAt W) (pack I z)

theorem inputLegal (z : Hom W I.E) :
    Legal (@I.model.table) (.snoc .nil sumTy) (input I z) :=
  extendInput (M := I.model) WF.nil (fun j => Fin.elim0 j) (name I W) _

theorem projection (z : Hom W I.E) :
    Eval (@I.model.table) (input I z) (.fst (.var 0)) ((I.baseTy W).elem ⟨I.p.comp z,rfl⟩) ∧
    Eval (@I.model.table) (input I z) (.snd (.var 0)) ((I.atMap (I.p.comp z)).elem ⟨z,rfl⟩) := by
  have h : Eval (@I.model.table) (input I z) (.var 0) ((total I W).elem (pack I z)) := .var _ 0
  exact ⟨.fst h,.snd h⟩

theorem inputPull (z : Hom W I.E) (g : Hom V W) :
    (input I z).pull g = input I (z.comp g) := by
  apply congrArg (Open.Env.mk _)
  funext i
  obtain rfl : i = 0 := Fin.eq_zero i
  exact congrArg (Tagged.Elem.mk (total I W).tag)
    (tuple_natural (b := (fiberOn I W).name) ⟨I.p.comp z,rfl⟩ ⟨z,rfl⟩ g).symm

end
end RSTT.Simplicial.Split.Groth
