import FlatParameters.LocalSums
import FlatParameters.AtProjection

/-! Locality of the gluing of a display projection, including the
case of an uninhabited test. -/

namespace RSTT.FlatParameters.Derivation.LocalFamilies
open TT Script Sorting PointedRezk
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

def shiftSpec := piT (U 0) fun t => piT (U 0) fun a =>
  piT (U 0) fun b => arr (equiv a b) (arr (localType t a) (localType t b))

def shiftTerm := lam (U 0) fun t => lam (U 0) fun a =>
  lam (U 0) fun b => lam (equiv a b) fun e => lam (localType t a) fun h =>
    transport 0 (U 0) (lam (U 0) (localType t)) a h b (fst (fst (app (ua a b) e)))

theorem shiftChecked : Every .empty shiftTerm.read shiftSpec.read :=
  verified (t := shiftTerm) (a := shiftSpec) 75 (by unfold derivable; decide +kernel)

def overFiber (c p y : Script) := fiberT (sig c (app p)) (projection c p) y
def fiberSpec := piT (U 0) fun c => piT (arr c (U 0)) fun p => piT c fun y =>
  equiv (app p y) (overFiber c p y)

def fiberProof :=
  Expr.bind .lam (.univ 0) (.bind .lam ((Expr.var 0).fn (.univ 0))
    (.bind .lam (.var 1) (Display.pointComparison 0 0 (.var 2) (.var 1) (.var 0))))

theorem fiberTyped (Γ : Env) : Judges Γ fiberProof fiberSpec.read := by
  exact .lam (.typeU 0) (.lam
    (Judges.fn (i:=0) (j:=1) (a:=.var 0) (b:=.univ 0) .here (.typeU 0))
    (.lam (Judges.here (Γ:=Γ) (a:=.univ 0) |>.wk _)
      (Display.pointComparisonTyped (i:=0) (j:=0) (a:=.var 2) (p:=.var 1) (y:=.var 0)
        ((Judges.here.wk _).wk _) (.wk Judges.here _) .here)))

def gl (c p d : Script) := sig c fun y => arr d (overFiber c p y)

def glSpec := piT (U 0) fun t => piT (U 0) fun c =>
  piT (arr c (U 0)) fun p => piT (U 0) fun d =>
    arr (localType t c) (arr (piT c fun y => localType t (app p y))
      (localType t (gl c p d)))

def glBody := lam (sigmaSpec 0) fun sums => lam (piSpec 0) fun funcs =>
  lam shiftSpec fun along => lam fiberSpec fun eq =>
  lam (U 0) fun t => lam (U 0) fun c => lam (arr c (U 0)) fun p => lam (U 0) fun d =>
  lam (localType t c) fun h => lam (piT c fun y => localType t (app p y)) fun k =>
    let b := lam c fun y => arr d (overFiber c p y)
    let v := lam c fun y =>
      let e := app (bin eq c p) y
      let u := overFiber c p y
      let w := app (bin (bin along t (app p y)) u e) (app k y)
      bin (bin funcs t d) (lam d fun _ => u) (lam d fun _ => w)
    app (bin (bin sums t c) b h) v

def glInputs := arr (sigmaSpec 0) (arr (piSpec 0) (arr shiftSpec (arr fiberSpec glSpec)))

theorem glChecked : Every .empty glBody.read glInputs.read :=
  verified (t := glBody) (a := glInputs) 95 (by unfold derivable; decide +kernel)

def glProof :=
  evaluate (evaluate (shift 0 glBody.read) LocalFamilies.sigmaProof LocalFamilies.piProof)
    (shift 0 shiftTerm.read) fiberProof

theorem glTyped (Γ : Env) : Judges Γ glProof glSpec.read := by
  have e : Judges Γ (shift 0 glBody.read) ((sigmaSpec 0).read.fn
      ((piSpec 0).read.fn (shiftSpec.read.fn (fiberSpec.read.fn glSpec.read)))) :=
    glChecked.closed 0 Γ
  have k := (e.applyFn (LocalFamilies.sigmaTyped Γ)).applyFn (LocalFamilies.piTyped Γ)
  exact (k.applyFn (shiftChecked.closed 0 Γ)).applyFn (fiberTyped Γ)

end RSTT.FlatParameters.Derivation.LocalFamilies
