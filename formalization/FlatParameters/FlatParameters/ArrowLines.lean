import FlatParameters.ArrowDecorated

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Arrow
open Script Sorting

def sections (i a : Script) := piT i (app a)
def transf (i a b : Script) := piT i fun j => arr (app a j) (app b j)
def image (i f v : Script) := lam i fun j => bin f j (app v j)
def markedMap (i a b f p q h : Script) :=
  lam (total (sections i a) p) fun z =>
    pair (total (sections i b) q) (image i f (fst z)) (bin h (fst z) (snd z))
def rest (i l r a : Script) := lam (sections i a) fun v =>
  outgoing i l (app a r) (app v r)
def matching (i l r a : Script) :=
  sig (sections i a) fun v => sig (arr i (app a r)) fun g => path (app v r) (app g l)
def lines (i l r a p : Script) := sig (matching i l r a) fun z => app p (fst z)
def lineMap (i l r a b f p q h : Script) :=
  lam (lines i l r a p) fun z =>
    let v := fst (fst z)
    let g := fst (snd (fst z))
    let w := snd (snd (fst z))
    let y := image i f v
    let u := sig (arr i (app b r)) fun t => path (app y r) (app t l)
    let k := pair u (lam i fun j => bin f r (app g j)) (ap (app f r) w)
    pair (lines i l r b q) (pair (matching i l r b) y k) (bin h v (snd z))
def overLines (n : Nat) (s : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script → Script → Script → Script → Script → Script) :=
  s (U n) fun i => s i fun l => s i fun r =>
  s (arr i (U n)) fun a => s (arr i (U n)) fun b => s (transf i a b) fun f =>
  s (arr (sections i a) (U n)) fun p => s (arr (sections i b) (U n)) fun q =>
  s (piT (sections i a) fun v => arr (app p v) (app q (image i f v))) (k i l r a b f p q)
def linesType (n : Nat) := overLines n piT fun i l r a b f p q h =>
  arr (eqv (total (sections i a) p) (total (sections i b) q) (markedMap i a b f p q h))
    (arr (eqv (app a r) (app b r) (app f r))
      (eqv (lines i l r a p) (lines i l r b q) (lineMap i l r a b f p q h)))
def linesBody (n : Nat) := lam (outType n) fun t => lam (ruleAt n) fun j =>
  overLines n lam fun i l r a b f p q h =>
    let x := sections i a
    let y := sections i b
    let m := markedMap i a b f p q h
    lam (eqv (total x p) (total y q) m) fun u =>
    lam (eqv (app a r) (app b r) (app f r)) fun v =>
      let k := lam (total x p) fun z =>
        onOutgoing i l (app a r) (app b r) (app f r) (app (fst z) r)
      let w := lam (total x p) fun z =>
        app (bin (bin (bin t i l) (app a r) (app b r)) (app f r) (app (fst z) r)) v
      let e := bin (bin (bin j x y) p q) (rest i l r a) (rest i l r b)
      bin (bin e m k) u w
def linesInputs (n : Nat) := arr (outType n) (arr (ruleAt n) (linesType n))
theorem linesBodyTyped : Every .empty (linesBody 0).read (linesInputs 0).read :=
  verified (t := linesBody 0) (a := linesInputs 0) 80 (by unfold derivable; decide +kernel)

def linesOp := evaluate (shift 0 (linesBody 0).read) outOp decoratedOp
theorem linesTyped (Γ : Env) : Judges Γ linesOp (linesType 0).read := by
  have t : Judges Γ (shift 0 (linesBody 0).read)
      ((outType 0).read.fn ((ruleAt 0).read.fn (linesType 0).read)) :=
    linesBodyTyped.closed 0 Γ
  exact (t.applyFn (outTyped Γ)).applyFn (decoratedTyped Γ)
end Arrow
end RSTT.FlatParameters.Derivation
