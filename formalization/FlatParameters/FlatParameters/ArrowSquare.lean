import FlatParameters.ArrowInduction

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace ArrowIdentity
open Script
open SmallPower (call run apply5)

def tail (a : Script) := sig (U 0) (arr a)
def arrows := sig (U 0) tail
def edge (a b f : Script) := pair arrows a (pair (tail a) b f)
def square (a f g h k : Script) := path (lam a fun z => app k (app f z))
  (lam a fun z => app g (app h z))
def statement (a b c d f g h k : Script) := arr (square a f g h k)
  (path (edge a b f) (edge c d g))
def last (a b c f h d k : Script) := piT (arr c d) fun g => statement a b c d f g h k
def next (a b f c h : Script) := piT (U 0) fun d =>
  piT (equiv b d) fun k => last a b c f h d (fst k)
def source (z : Script → Script → Script → Script)
    (k : Script → (Script → Script) → Script) :=
  k (U 0) fun a => k (U 0) fun b => k (arr a b) (z a b)

def reflexiveType := source (fun a b f => last a b a f (idF a) b (idF b)) piT
def reflexive := source (fun a b f =>
  lam (arr a b) fun g => lam (square a f g (idF a) (idF b)) fun r =>
  let s := arr a b
  let u := lam a (app f)
  let v := lam a (app g)
  let t := joinPath 0 s f u v (reversePath 0 s u f (eta f)) r
  ap (lam s (edge a b)) (asT (joinPath 0 s f v g t (eta g)) (path f g))) lam

def rightType := source (fun a b f => next a b f a (idF a)) piT
def rightArgs := arr inductionType (arr reflexiveType rightType)
def right := lam inductionType fun ind => lam reflexiveType fun reflCase =>
  source (fun a b f => run ind b (lam (U 0) fun d =>
    lam (arr b d) (last a b a f (idF a) d)) (run reflCase a b f)) lam

def squareType := source (fun a b f => piT (U 0) fun c =>
  piT (equiv a c) fun h => next a b f c (fst h)) piT
def squareArgs := arr inductionType (arr rightType squareType)
def both := lam inductionType fun ind => lam rightType fun same =>
  source (fun a b f => run ind a (lam (U 0) fun c =>
    lam (arr a c) (next a b f c)) (run same a b f)) lam

theorem reflexiveChecked : Every .empty reflexive.read reflexiveType.read :=
  verified (t := reflexive) (a := reflexiveType) 80 (by unfold derivable; decide +kernel)

theorem rightChecked : Every .empty right.read rightArgs.read :=
  verified (t := right) (a := rightArgs) 80 (by unfold derivable; decide +kernel)

theorem bothChecked : Every .empty both.read squareArgs.read :=
  verified (t := both) (a := squareArgs) 80 (by unfold derivable; decide +kernel)



def bySquare := app (app both inductionOp) (app (app right inductionOp) reflexive)
theorem bySquareChecked : Every .empty bySquare.read squareType.read :=
  (bothChecked.app inductionOpChecked).app ((rightChecked.app inductionOpChecked).app reflexiveChecked)

end ArrowIdentity
end RSTT.FlatParameters.Derivation
