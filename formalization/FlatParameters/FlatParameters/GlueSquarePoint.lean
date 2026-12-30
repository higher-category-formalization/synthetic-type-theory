import FlatParameters.ArrowReturn

namespace RSTT.FlatParameters.Derivation.GlueSquares
open TT TT.Form TT.Induction Disjunction
open MarkedRows.Variables (valid checkOpen)
set_option maxRecDepth 32000
set_option maxHeartbeats 5800000

namespace Open
open ArrowIdentity (record criterion)
def relation (a f g h k : Form) := all a fun z => eq (app k (app f z)) (app g (app h z))
def scope := ([relation (free 0) (free 4) (free 5) (free 6) (free 7) 10,
  isEquiv (free 1) (free 3) (free 7) 9, isEquiv (free 0) (free 2) (free 6) 8,
  arr (free 1) (free 3) 7, arr (free 0) (free 2) 6, arr (free 2) (free 3) 5, arr (free 0) (free 1) 4,
  U 0 3, U 0 2, U 0 1, U 0 0] : List Expr).foldr (fun a t => Scope.bind t a) Scope.empty
def statement := eq (record (free 0) (free 1) (free 4)) (record (free 2) (free 3) (free 5))
def proof := lam criterion fun bySquare => lam GluingHorn.fe fun ext =>
  let a := free 0
  let b := free 1
  let c := free 2
  let d := free 3
  let f := free 4
  let g := free 5
  let h := free 6
  let k := free 7
  let u := pair (Form.sum (arr a c) (isEquiv a c)) h (free 8)
  let v := pair (Form.sum (arr b d) (isEquiv b d)) k (free 9)
  let p := five ext a (lam a fun _ => d) (lam a fun z => app k (app f z))
    (lam a fun z => app g (app h z)) (free 10)
  three (six bySquare a b f c u d) v g p
def inputs := arr criterion (arr GluingHorn.fe statement)
theorem checked : Every scope.env (proof 11) (inputs 11) :=
  checkOpen (σ:=scope) (by unfold valid; decide +kernel)
end Open

end RSTT.FlatParameters.Derivation.GlueSquares
