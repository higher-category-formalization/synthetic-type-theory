import FlatParameters.RhoRelation

/-! Decompose both arrows into sections and encode their common-vertex path over the two projected endpoints. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

namespace Outer

def based (i b t : Script) := lam (arr i t) fun f => lam (arr i t) fun g =>
  path (app f b) (app g b)
def shared (i b t : Script) := relation (arr i t) (based i b t)
def levels (_i b x a f g : Script) :=
  pathCode x a (app (fst f) b) (app (fst g) b) (app (snd f) b) (app (snd g) b)
def displayedAt (i b x a : Script) :=
  let d := Actual.displayed i x a
  lam d fun f => lam d (levels i b x a f)
def arranged (i b x a : Script) :=
  let d := Actual.displayed i x a
  sig d fun f => sig d (levels i b x a f)
def codeAt (n : Nat) (i b x a : Script) :=
  let d := Actual.diagram i x a
  lam d fun f => lam d fun g => encode n x a (app f b) (app g b)
def splitBoth (n : Nat) (i b x a : Script) :=
  changeBoth (Actual.diagram i x a) (Actual.displayed i x a) (Actual.extract i x a)
    (based i b (full x a)) (displayedAt i b x a) (codeAt n i b x a)
def withPoint (n : Nat) (bind : Script → (Script → Script) → Script)
    (body : Script → Script → Script → Script → Script) :=
  bind (U 0) fun i => bind i fun b => bind (U n) fun x => bind (arr x (U 0)) (body i b x)
def splitType (n : Nat) := withPoint n piT fun i b x a =>
  eqv (shared i b (full x a)) (arranged i b x a) (splitBoth n i b x a)
def splitAct (n : Nat) := lam (allPairs n) fun onPaths =>
  lam (Actual.decompose n) fun onArrows => lam (relationType n) fun combine =>
  withPoint n lam fun i b x a =>
    let t := Actual.diagram i x a
    let h := lam t fun f => lam t fun g => bin (bin onPaths x a) (app f b) (app g b)
    via combine t (Actual.displayed i x a) (Actual.extract i x a)
      (based i b (full x a)) (displayedAt i b x a) (codeAt n i b x a)
      (app (bin onArrows i x) a) h
def splitArgs (n : Nat) := arr (allPairs n) (arr (Actual.decompose n)
  (arr (relationType n) (splitType n)))
theorem splitChecked0 : Every .empty (splitAct 0).read (splitArgs 0).read :=
  verified (t := splitAct 0) (a := splitArgs 0) 85 (by unfold derivable; decide +kernel)
theorem splitChecked1 : Every .empty (splitAct 1).read (splitArgs 1).read :=
  verified (t := splitAct 1) (a := splitArgs 1) 85 (by unfold derivable; decide +kernel)
def splitProof (n : Nat) := Expr.two .app
  (evaluate (splitAct n).read (anyPoints n) (Actual.toPair n)) (relationProof n)
theorem splitTyped0 (Γ : Env) : Judges Γ (splitProof 0) (splitType 0).read :=
  (((splitChecked0.closed 0 Γ).app (anyTyped0 Γ)).app
    (Actual.decomposeReady0 Γ)).app (relationTyped0 Γ)
theorem splitTyped1 (Γ : Env) : Judges Γ (splitProof 1) (splitType 1).read :=
  (((splitChecked1.closed 0 Γ).app (anyTyped1 Γ)).app
    (Actual.decomposeReady1 Γ)).app (relationTyped1 Γ)
end Outer
end RSTT.FlatParameters.Derivation.Promotion.Rho
