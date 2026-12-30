import FlatParameters.MarkedWiring
import FlatParameters.MarkedLocal

/-! The actual triangle witnesses and both consequences of the same
unary locality term imply locality of any decorated edge. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (arrow)
open GluingHorn (simpleCode mapTo)
open GlueLift (zeros)
open Promotion.DiagramTest (P pTyped)
set_option maxRecDepth 46000
set_option maxHeartbeats 13400000

def marked (i b m s : Form) := all (arr i i) fun k => edgeTest i b m s (zeros i b k)
def finishing := param all fun i b t u w m r =>
  all (arr (U 0) (U 0)) fun s => arr (relabel i t u w m r) (arr (recognize i t u w m r)
    (arr (guided t r s) (arr (gatesAll i b s) (arr (cutAll i b t u s r) (marked i b m s)))))
def finish := lam localStep fun step => param lam fun i b t u w m r =>
  lam (arr (U 0) (U 0)) fun s => lam (relabel i t u w m r) fun read =>
  lam (recognize i t u w m r) fun back => lam (guided t r s) fun guide =>
  lam (gatesAll i b s) fun gs => lam (cutAll i b t u s r) fun cuts => lam (arr i i) fun k =>
    let q := zeros i b k
    let c := five guide w (mapTo t q u) (app q b) (mapTo t (app gs k) u) (app cuts k)
    six (six step i b t u w m) r s q read back c

theorem finishChecked : Every .empty (finish 0) (arr localStep finishing 0) :=
  validate (by unfold accepts; decide +kernel)
def finishOp := Expr.two .app (finish 0) localOp
theorem finishReady : Every .empty finishOp (finishing 0) := finishChecked.app localReady

def concrete := marked I lo P simpleCode
def start := evaluate (evaluate (evaluate (evaluate finishOp (I 0) (lo 0)) (TT.simplex 0)
  (row 0)) (zero 0) (P 0)) (test 0) Categories.simplicial
def pre := evaluate start RelativeGluing.diagonalOp RelativeGluing.localOp
def edgeOp (v : Expr) := Expr.two .app (evaluate pre guidedOp (.two .app gateOp v))
  (RelativeGluing.diagonalCutOp v)
theorem edgeTyped {Γ : Env} {v : Expr} (hv : Judges Γ v (GluingHorn.LocalCut.localUnary 0)) :
    Judges Γ (edgeOp v) (concrete 0) := by
  have a := (((RelativeGluing.specialize finishReady Γ).app (.basic .interval)).app
    (.basic .lo)).app (Triangle.shapeTyped Γ)
  have b := ((a.app (rowTyped Γ)).app (zeroTyped Γ)).app (pTyped Γ)
  have c := (b.app (testTyped Γ)).app (Categories.simplicialTyped Γ)
  have d := (c.app (fromLocalTyped Γ)).app (toLocalTyped Γ)
  exact ((d.app (guidedTyped Γ)).app (gatesTyped hv)).app (cutTyped hv)
end RSTT.FlatParameters.Derivation.MarkedRows
