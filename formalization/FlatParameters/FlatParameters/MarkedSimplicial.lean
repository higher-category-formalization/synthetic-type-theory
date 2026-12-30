import FlatParameters.MarkedDisplay
import FlatParameters.RelativeGlueCut

/-! The matching condition takes place in the fiber at x.
Locality of both endpoint fibers suffices, with no locality
assumption on the indexing type of the matching equations. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction Horn
open RelativeGluing (localSum localArrow localPath localFiber)
open MarkDistribution (under fibers follows)
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

def underLocal := all (U 0) fun c => all (U 0) fun w => all (U 0) fun b =>
  all (arr b (U 0)) fun d => all b fun x => all (app d x) fun t =>
  all b fun y => all (arr w (eq y x)) fun h =>
    arr (TT.localAt c (app d x)) (arr (TT.localAt c (app d y))
      (TT.localAt c (under w b d x t y h)))

def underTerm := lam localSum fun pairs => lam localArrow fun funcs => lam localPath fun paths =>
  lam (U 0) fun c => lam (U 0) fun w => lam (U 0) fun b => lam (arr b (U 0)) fun d =>
  lam b fun x => lam (app d x) fun t => lam b fun y => lam (arr w (eq y x)) fun h =>
  lam (TT.localAt c (app d x)) fun u => lam (TT.localAt c (app d y)) fun v =>
    let law := lam (app d y) (follows w b d x t y h)
    let per := lam (app d y) fun r =>
      let value := fun i => carry 0 b d y r x (app h i)
      let q := lam w fun i => eq (value i) t
      four funcs c w q (lam w fun i => five paths c (app d x) u (value i) t)
    five pairs c (app d y) law v per

def underArgs := arr localSum (arr localArrow (arr localPath underLocal))
theorem underChecked : Every .empty (underTerm 0) (underArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def underOp := Expr.two .app (evaluate (underTerm 0) LocalFamilies.sigmaProof LocalFamilies.piProof)
  RelativeGluing.localIdOp
theorem underTyped (Γ : Env) : Judges Γ underOp (underLocal 0) := by
  have p : Judges Γ (underTerm 0) (underArgs 0) := underChecked.closed 0 Γ
  have e : Judges Γ RelativeGluing.localIdOp (localPath 0) :=
    RelativeGluing.localIdTyped.closed 0 Γ
  exact ((p.app (LocalFamilies.sigmaTyped Γ)).app (LocalFamilies.piTyped Γ)).app e

def simpleRule (s : Form) := all (U 0) fun w => all (U 0) fun a => all (U 0) fun b =>
  all (arr a b) fun f => arr (app s a) (arr (app s b)
    (all b fun x => all (Form.fiber a f x) fun t => all b fun y =>
    all (arr w (eq y x)) fun h => app s (under w b (fibers a b f) x t y h)))

def simpleType := all (U 0) fun i => all (GluingHorn.op i) fun m =>
  simpleRule (lam (U 0) (GluingHorn.simple i m))
def simpleBody := lam underLocal fun applyLaw => lam localFiber fun fib =>
  lam (U 0) fun i => lam (GluingHorn.op i) fun m =>
  lam (U 0) fun w => lam (U 0) fun a => lam (U 0) fun b => lam (arr a b) fun f =>
  lam (GluingHorn.simple i m a) fun u => lam (GluingHorn.simple i m b) fun v =>
  lam b fun x => lam (Form.fiber a f x) fun t => lam b fun y => lam (arr w (eq y x)) fun h =>
  lam i fun j => lam i fun k =>
    let c := either (ord m j k) (ord m k j)
    let atPoint := six fib c a b f (two u j k) (two v j k)
    let start := six applyLaw c w b (fibers a b f) x t
    four start y h (app atPoint x) (app atPoint y)
def simpleArgs := arr underLocal (arr localFiber simpleType)
theorem simpleChecked : Every .empty (simpleBody 0) (simpleArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def simpleOp := evaluate (evaluate (simpleBody 0) underOp RelativeGluing.atFiber)
  (I 0) (GluingHorn.meet 0)
theorem simpleTyped (Γ : Env) : Judges Γ simpleOp (simpleRule GluingHorn.simpleCode 0) := by
  have k : Judges Γ (simpleBody 0) (simpleArgs 0) := simpleChecked.closed 0 Γ
  have e := (k.app (underTyped Γ)).app (RelativeGluing.atFiberTyped Γ)
  exact (e.app (.basic .interval)).app (.basic .meet)

end RSTT.FlatParameters.Derivation.MarkedRows
