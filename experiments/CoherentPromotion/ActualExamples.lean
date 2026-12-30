import FlatParameters.RhoCodeComparison

/-! Direct computations of the ordinary restriction and the comparison
of common-vertex codes, including the path in the base horn. -/

open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open TT.Form TT.Induction Disjunction Horn Promotion Promotion.Geometry
open Promotion.Rho Promotion.Rho.Pullback Promotion.Rho.Outer Promotion.Rho.Outer.Ordinary
open Squares (X A stage)
set_option maxRecDepth 32000
set_option maxHeartbeats 7200000

namespace ActualExamples

def totalHorn := Form.sum Family.arrows fun f =>
  Form.sum Family.arrows fun g => eq (app f lo) (app g lo)
def boundary := Form.sum Family.triangles fun t =>
  Form.sum totalHorn fun h => eq (app toBase h) (app Standard.res t)
example (Γ : Env) : Judges (stage Γ 0) (Seam.rho 0 5) (arr (arr TT.simplex Family.whole) boundary 5) :=
  Seam.rhoTyped0 Γ
example (Γ : Env) : Judges (stage Γ 1) (Seam.rho 1 5) (arr (arr TT.simplex Family.whole) boundary 5) :=
  Seam.rhoTyped1 Γ
def H := free 5
def twoFaces := fst (snd (app (Seam.rho 1) H))
example : Conv (fst twoFaces 6) (compose I H TT.edge01 6) :=
  ((conversion _ _ 90).get (by decide +kernel)).down
example : Conv (fst (snd twoFaces) 6) (compose I H TT.diagonal 6) :=
  ((conversion _ _ 90).get (by decide +kernel)).down
example : Conv (snd (snd twoFaces) 6)
    (ap (lam (le lo lo) fun r => app H (TT.triangleAt lo lo r))
      (four uniq lo lo (app low lo) (app Promotion.same lo)) 6) :=
  ((conversion _ _ 90).get (by decide +kernel)).down
example (Γ : Env) : Judges (stage Γ 1) (Seam.firstPath 5)
    ((all Literal.source fun h => eq (app front (app (Seam.rho 1) h)) (app Literal.direct h)) 5) :=
  Seam.retainedTyped1 Γ

open Seam (inputs)
open Seam.Joint (fromTotal fromSections sameAt specialize assembled)
def comparison (n : Nat) := inputs n all fun p x a f l r q =>
  all (U n) fun u => all (arr (sameAt f l r) u) fun k =>
  eq (specialize (fromTotal n) p x a f l r q u k)
    (specialize (fromSections n) p x a f l r q u k)
example (Γ : Env) : Judges Γ (assembled 0 0) (comparison 0 0) := Seam.Joint.fullTyped0 Γ
example (Γ : Env) : Judges Γ (assembled 1 0) (comparison 1 0) := Seam.Joint.fullTyped1 Γ

end ActualExamples
