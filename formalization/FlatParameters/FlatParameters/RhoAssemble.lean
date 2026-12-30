import FlatParameters.RhoHornStep

/-! Assemble equivalences over each base triangle and add the path in the pullback. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

namespace Pullback

def sectionAt (a p f : Script) := lam a fun z => app p (app f z)
def assemble (a x p f q k : Script) :=
  lam (full a q) fun z =>
    pair (loose a x p f) (fst z)
      (includeAt x p (app f (fst z)) (bin k (fst z) (snd z)))
def assemblyData (n : Nat) (bind : Script → (Script → Script) → Script)
    (body : Script → Script → Script → Script → Script → Script → Script) :=
  testData n bind fun a x p f => bind (arr a (U 0)) fun q =>
  bind (eachMap a q (sectionAt a p f)) (body a x p f q)
def assembled (n : Nat) := assemblyData n piT fun a x p f q k =>
  arr (eachEquiv a q (sectionAt a p f) k)
    (eqv (full a q) (loose a x p f) (assemble a x p f q k))
def assembleStep (n : Nat) := lam (claim n) fun H => lam (Actual.alongAll n) fun total =>
  lam (Actual.chain n) fun compose => assemblyData n lam fun a x p f q k =>
    let s := sectionAt a p f
    lam (eachEquiv a q s k) fun h =>
      Actual.chainAt compose (full a q) (full a s) (loose a x p f)
        (totalAct a q s k) (canonical a x p f) (act total a q s k h) (bin (bin H a x) p f)
def assembleArgs (n : Nat) := arr (claim n) (arr (Actual.alongAll n) (arr (Actual.chain n) (assembled n)))
theorem assembleChecked0 : Every .empty (assembleStep 0).read (assembleArgs 0).read :=
  verified (t := assembleStep 0) (a := assembleArgs 0) 125 (by unfold derivable; decide +kernel)
theorem assembleChecked1 : Every .empty (assembleStep 1).read (assembleArgs 1).read :=
  verified (t := assembleStep 1) (a := assembleArgs 1) 125 (by unfold derivable; decide +kernel)
def assembledProof (n : Nat) := Expr.two .app
  (evaluate (assembleStep n).read (proof n) (Actual.totalize n).read) (Actual.composeEquiv n)
theorem assembledReady0 (Γ : Env) : Judges Γ (assembledProof 0) (assembled 0).read :=
  (((assembleChecked0.closed 0 Γ).app (ready0 Γ)).app
    (Actual.totalize0.closed 0 Γ)).app (Actual.composeTyped0 Γ)
theorem assembledReady1 (Γ : Env) : Judges Γ (assembledProof 1) (assembled 1).read :=
  (((assembleChecked1.closed 0 Γ).app (ready1 Γ)).app
    (Actual.totalize1.closed 0 Γ)).app (Actual.composeTyped1 Γ)
end Pullback
end RSTT.FlatParameters.Derivation.Promotion.Rho
