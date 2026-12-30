import FlatParameters.ShortEdgesData
import FlatParameters.ShortEdgesRight
import FlatParameters.ShortEdgesLift

/-! Every section with the prescribed compatibility gives the
left inverse. Choose such sections by dependent horn filling. -/

namespace RSTT.FlatParameters.Derivation.ShortEdges
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

def leftTerm := lam onRead fun c =>
  setup lam fun d => lam (arr d.i (U 0)) fun a => lam (d.inner a) fun e =>
    lam (d.selection a) fun k => lam (d.triangles a) fun t =>
      let x := app k (app (d.project a) t)
      four (applyFrame c d) a e t x

def leftDirect := setup all fun d => all (arr d.i (U 0)) fun a =>
  arr (d.inner a) (all (d.selection a) fun k => all (d.triangles a) fun t =>
    eq (fst (app k (app (d.project a) t))) t)
theorem leftChecked : Every .empty (leftTerm 0) (arr onRead leftDirect 0) :=
  validate (by unfold accepts; decide +kernel)

def leftType := setup all fun d => all (arr d.i (U 0)) fun a =>
  arr (d.inner a) (all (d.selection a) (d.left a))
theorem leftSort : Every .empty (leftType 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)
theorem leftBeta : Conv (leftDirect 0) (leftType 0) := by
  iterate 12 apply Conv.bind (.refl _)
  exact .two (.symm .beta) (.refl _)

def leftOp := Expr.two .app (leftTerm 0) readOp
theorem leftTyped (Γ : Env) : Judges Γ leftOp (leftType 0) := by
  have k : Judges Γ (leftTerm 0) (arr onRead leftDirect 0) := leftChecked.closed 0 Γ
  exact (k.app (readTyped Γ)).conv (leftSort.closed 0 Γ) leftBeta

def chooseTerm := lam togetherType fun c =>
  setup lam fun d => lam (arr d.i (U 0)) fun a => lam (d.inner a) fun e =>
    lam (d.rim a) fun z => five (applyFrame c d) a (fst z) (fst (snd z)) (snd (snd z)) e
def chooseType := setup all fun d => all (arr d.i (U 0)) fun a => arr (d.inner a) (d.selection a)
theorem chooseChecked : Every .empty (chooseTerm 0) (arr togetherType chooseType 0) :=
  validate (by unfold accepts; decide +kernel)
def chooseOp := Expr.two .app (chooseTerm 0) togetherOp
theorem chooseTyped (Γ : Env) : Judges Γ chooseOp (chooseType 0) := by
  have k : Judges Γ (chooseTerm 0) (arr togetherType chooseType 0) := chooseChecked.closed 0 Γ
  exact k.app (togetherTyped Γ)

end RSTT.FlatParameters.Derivation.ShortEdges
