import FlatParameters.CollapseFace

/-! Initial objects in a space of edges with a realization in a Rezk type. The two return triangles only need to exist for opposite edges. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Inverses
open Script Sorting

def types (i : Nat) (z : Script) := arr z (arr z (U i))
def draw (a z m : Script) := piT z fun x => piT z fun y => traces a z (bin m x y)
def atTop (_a b z m r : Script) := piT z fun x => piT z fun y => piT (bin m x y) fun k =>
  path (app (app (bin r x y) k) b) y
def units (a z m r : Script) := piT z fun x => unitAt a (bin m x x) (bin r x x) x

def pairs (b : Script → (Script → Script) → Script) (z m : Script)
    (k : Script → Script → Script → Script → Script) :=
  b z fun x => b z fun y => b (bin m x y) fun p => b (bin m y x) (k x y p)

def turning (a t e f d z m r : Script) := pairs piT z m fun x y p _ =>
  let l := app (bin r x y) p
  prod (turn a t e d z l (bin m x x) (bin r x x))
    (turn a t f d z l (bin m y y) (bin r y y))

def initial (z m x : Script) := piT z fun w => contr (bin m x w)
def uniqueInitial (z m : Script) := piT z fun x => piT z fun y =>
  arr (initial z m x) (arr (initial z m y) (path x y))

def argument (i : Nat) (a t c e f d h z : Script) :=
  arr (diagrams a t c e f d h z) (piT a fun b => piT (types i z) fun m =>
  piT (draw a z m) fun r => arr (atTop a b z m r)
    (arr (units a z m r) (arr (turning a t e f d z m r) (uniqueInitial z m))))
def theoremType (i : Nat) := shapes i piT (argument i)

def proofBody (i : Nat) := lam (compareType i) fun k => lam (flattenType i) fun j =>
  shapes i lam fun a t c e f d h z =>
  lam (diagrams a t c e f d h z) fun test => lam a fun b => lam (types i z) fun m =>
  lam (draw a z m) fun r => lam (atTop a b z m r) fun top =>
  lam (units a z m r) fun idt => lam (turning a t e f d z m r) fun comp =>
  lam z fun x => lam z fun y => lam (initial z m x) fun u => lam (initial z m y) fun v =>
    let p := fst (app u y)
    let q := fst (app v x)
    let l := app (bin r x y) p
    let tris := bin (bin comp x y) p q
    let face := fun g w init s =>
      let cl := bin (bin (bin (bin j a t) g d) z w) l (bin m w w)
      app (bin (app cl (bin r w w)) (app idt w) (app init w)) s
    let compare := bin (bin (bin (bin k a t) c e) f d) h z
    let endAt := bin (bin (bin compare test b) x y) l (app (bin top x y) p)
    bin endAt (face e x u (fst tris)) (face f y v (snd tris))
def proofInputs (i : Nat) := arr (compareType i) (arr (flattenType i) (theoremType i))

theorem proofBodyTyped : Every .empty (proofBody 0).read (proofInputs 0).read :=
  verified (t := proofBody 0) (a := proofInputs 0) 80 (by unfold derivable; decide +kernel)


def proof := bin (proofBody 0) compareProof flattenProof
theorem proofTyped : Every .empty proof.read (theoremType 0).read :=
  (proofBodyTyped.app compareTyped).app flattenTyped

end Inverses
end RSTT.FlatParameters.Derivation
