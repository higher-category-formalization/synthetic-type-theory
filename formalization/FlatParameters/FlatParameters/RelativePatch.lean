import FlatParameters.RelativeEdges

namespace RSTT.FlatParameters.Derivation.Relative
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

def throughEdges :=
  lam reorderType fun f => lam sectionType fun g => lam edgesType fun t =>
  boundaryArgs lam fun a b e m s v w r d l k h =>
  lam (resultAt a b e m v w (curryD a m d) l k) fun u =>
    let q := app (six f a b e m s d) (fst u)
    let z := two (six g a b e m s d) (fst u) q
    two (six (six t a b e m s v) w r d l k h) u z

def throughType := boundaryArgs all fun a b e m _ v w _ d l k _ =>
  arr (resultAt a b e m v w (curryD a m d) l k) (patch a b e m v w d l k)
def throughInputs := arr reorderType (arr sectionType (arr edgesType throughType))

theorem throughChecked : Every .empty (throughEdges 0) (throughInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def through := Expr.two .app (evaluate (throughEdges 0) reorderedOp (sectionTerm 0)) (toEdges 0)
theorem throughReady : Every .empty through (throughType 0) :=
  ((throughChecked.app reorderReady).app sectionChecked).app edgesChecked

def assemble :=
  lam coordinatesType fun u => lam throughType fun t =>
  boundaryArgs lam fun a b e m s v w r d l k h =>
    let q := six (six u a b e m s v) w r (curryD a m d) l k h
    app (six (six t a b e m s v) w r d l k h) q

def patchType := boundaryArgs all fun a b e m _ v w _ d l k _ =>
  patch a b e m v w d l k

def patchInputs := arr coordinatesType (arr throughType patchType)
theorem assembleChecked : Every .empty (assemble 0) (patchInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def patchOp := evaluate (assemble 0) coordinatesOp through
theorem patchTyped (Γ : Env) : Judges Γ patchOp (patchType 0) := by
  have h : Judges Γ (assemble 0) (patchInputs 0) := assembleChecked.closed 0 Γ
  have t : Judges Γ through (throughType 0) := throughReady.closed 0 Γ
  exact (h.app (coordinatesTyped Γ)).app t

end RSTT.FlatParameters.Derivation.Relative
