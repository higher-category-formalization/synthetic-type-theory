import FlatParameters.DiagonalReturn

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Inverses
open Script Sorting

abbrev Shapes := Script → Script → Script → Script → Script → Script → Script → Script → Script
def shapes (i : Nat) (b : Script → (Script → Script) → Script) (k : Shapes) :=
  b (U i) fun a => b (U i) fun t => b (U i) fun c =>
  b (arr a t) fun e => b (arr a t) fun f => b (arr a t) fun d => b (arr a c) fun h =>
  b (U i) (k a t c e f d h)

def across (a e f u v : Script) := piT a fun j => path (app u (app e j)) (app v (app f j))
def diagrams (a t c e f d h z : Script) :=
  piT (arr t z) fun u => piT (arr t z) fun v => piT (arr c z) fun x => piT (arr c z) fun y =>
    arr (across a e f u v) (arr (across a d h u x) (arr (across a d h v y)
      (piT t fun r => piT t fun s => path (app u r) (app u s))))

def closedFace (a t e d z l x : Script) :=
  sig (arr t z) fun u => prod (agree a e u l) (cap a d u x)

def compareType (i : Nat) := shapes i piT fun a t c e f d h z =>
  arr (diagrams a t c e f d h z) (piT a fun b => piT z fun x => piT z fun y =>
    piT (arr a z) fun l => arr (path (app l b) y)
      (arr (closedFace a t e d z l x) (arr (closedFace a t f d z l y) (path x y))))

def compareBody (i : Nat) := lam (endType i) fun k =>
  shapes i lam fun a t c e f d h z =>
  lam (diagrams a t c e f d h z) fun test => lam a fun b => lam z fun x => lam z fun y =>
  lam (arr a z) fun l => lam (path (app l b) y) fun top =>
  lam (closedFace a t e d z l x) fun q => lam (closedFace a t f d z l y) fun r =>
    let u := fst q
    let v := fst r
    let shared := lam a fun j =>
      let w := app v (app f j)
      let p := app (fst (snd q)) j
      let m := app (fst (snd r)) j
      joinPath i z (app u (app e j)) (app l j) w p (reversePath i z w (app l j) m)
    let n := bin (bin test u v) (lam c fun _ => x) (lam c fun _ => y)
    let all := bin (app n shared) (snd (snd q)) (snd (snd r))
    let m := bin (bin (bin (bin (bin k a t) e d) z u) x l) y b
    bin (bin m (snd (snd q)) (fst (snd q))) top all
def compareInputs (i : Nat) := arr (endType i) (compareType i)

theorem compareBodyTyped : Every .empty (compareBody 0).read (compareInputs 0).read :=
  verified (t := compareBody 0) (a := compareInputs 0) 80 (by unfold derivable; decide +kernel)


def compareProof := app (compareBody 0) (endProof 0)
theorem compareTyped : Every .empty compareProof.read (compareType 0).read :=
  compareBodyTyped.app endProofTyped

end Inverses
end RSTT.FlatParameters.Derivation
