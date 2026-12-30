import FlatParameters.GlobalPredicate

namespace RSTT.FlatParameters.Derivation.Promotion.DiagramTest
open TT TT.Form TT.Induction Disjunction Horn Geometry Extension
set_option maxRecDepth 32000
set_option maxHeartbeats 9400000

def P := lam (pow (U 0)) fun a => lam (TT.dsections a) (TT.localEdge a)
def localInput (i : Form) := all (arr i (U 0)) fun a => arr (Geometry.edge i a) (U 0)
def isLocalProp (i p : Form) :=
  all (arr i (U 0)) fun a => all (Geometry.edge i a) fun f => mere (two p a f)

def repeated (i a : Form) := lam i fun j => lam i fun _ => app a j
def comparison (i p t : Form) :=
  all (arr i (U 0)) fun a => all (Geometry.edge i a) fun f =>
    arr (two t (repeated i a) f) (two p a f)
theorem pTyped (Γ : Env) : Judges Γ (P 0) (localInput I 0) :=
  closed (TT.checked 115 (by decide +kernel)) Γ

theorem localProp (Γ : Env) :
    Judges Γ (LocalSelection.raw Selection.localProof) (isLocalProp I P 0) := by
  have b : Judges Γ (isLocalProp I P 0) (.univ 1) :=
    closed (TT.checked 145 (by decide +kernel)) Γ
  exact (LocalSelection.localEdgeProp Γ).conv b ((conversion _ _ 60).get (by decide +kernel)).down

def repeatedSource (i b m v r h : Form) :=
  let t := test i b m v r h
  all (arr i (U 0)) fun a =>
    let d := repeated i a
    universal i b m v r h d (app t d)
def returnProof :=
  atData fun i b m v r h =>
    arr (FixedHorn.interval (fun x y => arr y x) i b m v r h) (repeatedSource i b m v r h)
def perform :=
  lam (U 0) fun i => lam i fun b => lam (op i) fun m =>
  lam (lowerBound i b m) fun v => lam (reflexive i m) fun r =>
  lam (unique i m) fun h =>
  lam (FixedHorn.interval (fun x y => arr y x) i b m v r h) fun reflect =>
  lam (arr i (U 0)) fun a =>
    let d := repeated i a
    let q := app (test i b m v r h) d
    three reflect d q (lam (sideType i b d) fun f => lam (app q f) id)
theorem performChecked : Every .empty (perform 0) (returnProof 0) :=
  validate (by unfold accepts; decide +kernel)
def restore := Expr.two .app (onTriangles (perform 0)) FixedHorn.back
theorem returnTyped (Γ : Env) :
    Judges Γ restore (repeatedSource I lo meet low same uniq 0) := by
  have e := performChecked.closed 0 Γ
  have p := (((((e.app (.basic .interval)).app (.basic .lo)).app (.basic .meet)).app
    (.basic .botLe)).app (.basic .leSelf)).app (.basic .orderUnique)
  exact p.app (FixedHorn.backTyped Γ)
theorem returned : Conv (repeatedSource I lo meet low same uniq 0) (comparison I P T 0) :=
  ((conversion _ _ 70).get (by decide +kernel)).down

end RSTT.FlatParameters.Derivation.Promotion.DiagramTest
