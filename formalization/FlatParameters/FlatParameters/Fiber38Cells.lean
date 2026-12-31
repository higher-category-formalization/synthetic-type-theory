import FlatParameters.Fiber38Recover

/-! Path induction on both endpoint identifications extends
the computation on the diagonal to all fixed endpoints. -/
namespace RSTT.FlatParameters.Derivation.Fiber38
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 2000

def enough (i l r t d m g a b h : Form) :=
  covered (paths i l r t a b) (image i l r t d m a b)
    (liftType i l r t d m a b) (two g a b) h
def cells (i l r t d m g e a b p q : Form) :=
  enough i l r t d m g a b (flagged i l r t e a b p q)
def extensionType (i l r t d m g : Form) :=
  all t fun a => all t fun b => all (arr i t) fun e =>
    all (eq (app e l) a) fun p => all (eq (app e r) b) (cells i l r t d m g e a b p)
def endpointRule := params all fun i l r t d m =>
  all (sections i l r t d m) fun g =>
    arr (diagonal i l r t d m g) (extensionType i l r t d m g)
def endpointBody := params lam fun i l r t d m => lam (sections i l r t d m) fun g =>
  lam (diagonal i l r t d m g) fun u =>
  lam t fun a => lam t fun b => lam (arr i t) fun e =>
    let x := app e l
    let y := app e r
    let atPair := cells i l r t d m g e
    let seed := pair (atPair x y (refl x) (refl y)) (defaultAt i l r t d m e) (app u e)
    lam (eq x a) fun p => lam (eq y b) fun q =>
      let first := lam t fun c => lam (eq x c) fun h => atPair c y h (refl y)
      let last := lam t fun c => lam (eq y c) (atPair a c p)
      induction 1 t y last (induction 1 t x first seed a p) b q

theorem endpointChecked : Every .empty (endpointBody 0) (endpointRule 0) :=
  validate (by unfold accepts; decide +kernel)
end RSTT.FlatParameters.Derivation.Fiber38
