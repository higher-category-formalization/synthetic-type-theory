import ReedyModel.Evaluation.Comparison
import ReedyModel.Evaluation.Boundary
import ReedyModel.Evaluation.Formations
import ReedyModel.Evaluation.Read

/-!
# Descent to a Reedy realization, conditional on term evaluation

The hypotheses are operations and properties of a relation on raw
terms at expected semantic families. No interpretation of type syntax,
context object, action on a quotient, equality judgment or comparison
specific to 5.5 is an input.
-/
namespace RSTT.Simplicial.Split.Geometry.Graph
open Ordinary Descent Classifying Transfer Transfer.Double Families Parameter
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
variable {R : Evaluation.{u}} (h : Graph R)

structure Operations (R : Evaluation.{u}) : Prop where
  products : Products R
  extensions : Extensions R
  identity : Identity R
  reduces : Reduces R

variable (op : Operations R)
include op

theorem equations : h.reader.coords.Equations where
  toCovers := h.covers op.reduces
  signature := ⟨.bare theory⟩
  path := h.pathEq
  pi := h.piEq
  sigma := h.sigmaEq
  ext := h.extEq
  lam := h.lamEq op.products
  extLam _ w _ _ v u := h.extLamEq op.extensions w v u
  j := h.jEq op.identity
  jBeta := h.jBeta op.identity op.products
  piBeta _ _ _ := Coordinates.Computes.sound (h.computes op.reduces) h.independent .pi
  piEta _ := h.piEta op.products
  fstBeta _ _ _ _ := Coordinates.Computes.sound (h.computes op.reduces) h.independent .fstPair
  sndBeta _ _ _ _ _ _ := Coordinates.Computes.sound (h.computes op.reduces) h.independent .sndPair
  sigmaEta _ := h.sigmaEta op.products
  boundary := h.boundaryEq op.extensions
  extBeta _ _ _ _ _ _ _ _ _ :=
    Coordinates.Computes.sound (h.computes op.reduces) h.independent .ext
  extEta _ := h.extEta op.extensions

def realization : Realization (Classifying.model theory.bare) Split.model.{u} :=
  (h.equations op).laws.functor.realization

theorem recover {Γ : Context theory.bare} (x : Classifying.Value Γ) :
    (Classifying.interpret ((h.equations op).laws.functor.classifier
      (X := Γ) (Quotient.mk _ x.code)) x.ok).val = h.reader.termAt x :=
  (h.equations op).realization x

theorem segal55 {Γ : Context theory.bare} {a : Ty sig Γ.n Γ.m}
    (t : IsType Γ.base Γ.tel a) (g : Double.Hom terminal (h.reader.coords.obj Γ))
    {E : Double.{u}} (d : IsReedyFibrant (obj E))
    (p : Core.family (Γ := Γ) (D := h.reader.coords) t g = constant d) :
    Nonempty (Core.family (Γ := Γ) (D := h.reader.coords) (Segal.segalForm t) g).Value ↔
      IsSegalSpace (obj E) :=
  Core.segal55 (Γ := Γ) (h.equations op) t g
    (Core.Constructors.stable h.basic (h.constructors (h.restriction op.extensions))) d p

end
end RSTT.Simplicial.Split.Geometry.Graph
