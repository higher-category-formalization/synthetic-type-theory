import FlatParameters.ShortEdgesLeft

/-! A dependent inner family along the first coordinate gives
an equivalence from triangles to the two short edges with a matching
path. The first projection agrees with that of the long-edge test. -/

namespace RSTT.FlatParameters.Derivation.ShortEdges
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

def quasi := all (U 0) fun a => all (U 0) fun b => all (arr a b) fun f =>
  all (arr b a) fun g => arr (all a fun x => eq (app g (app f x)) x)
    (arr (all b fun y => eq (app f (app g y)) y) (isEquiv a b f))

def combine := lam quasi fun inv => lam chooseType fun c => lam leftType fun l =>
  lam rightType fun r =>
  setup lam fun d => lam (arr d.i (U 0)) fun a => lam (d.inner a) fun e =>
    let k := two (applyFrame c d) a e
    let h := three (applyFrame l d) a e k
    let p := two (applyFrame r d) a k
    six inv (d.triangles a) (d.rim a) (d.project a) (d.unmap a k) h p
def combined := setup all fun d => all (arr d.i (U 0)) fun a =>
  arr (d.inner a) (isEquiv (d.triangles a) (d.rim a) (d.project a))
def args := arr quasi (arr chooseType (arr leftType (arr rightType combined)))
theorem combineChecked : Every .empty (combine 0) (args 0) :=
  validate (by unfold accepts; decide +kernel)

def combinedOp := evaluate (evaluate (combine 0) (qinvRule 0).read chooseOp) leftOp rightOp
theorem combinedTyped (Γ : Env) : Judges Γ combinedOp (combined 0) := by
  have k : Judges Γ (combine 0) (args 0) := combineChecked.closed 0 Γ
  have q : Judges Γ (qinvRule 0).read (quasi 0) := qinv Γ 0
  exact (((k.app q).app (chooseTyped Γ)).app (leftTyped Γ)).app (rightTyped Γ)

def proof := Expr.two .app (Horn.shapeArgs combinedOp) (.basic .orderUnique)

theorem proofTyped (Γ : Env) : Judges Γ proof (result 0) :=
  ((((((((combinedTyped Γ).app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app
    (.basic .meet)).app (.basic .intervalSet)).app (.basic .botLe)).app (.basic .leTop)).app
    (.basic .orderUnique)

theorem firstβAt (a t : Form) (n : Nat) : Conv (fst (app (map a) t) n)
    (fst (app (TT.toBoundary a) t) n) :=
  .trans (.one .beta) (.trans .fst (.symm (.trans (.one .beta) .fst)))

end RSTT.FlatParameters.Derivation.ShortEdges
