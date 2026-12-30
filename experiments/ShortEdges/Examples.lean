import FlatParameters.ShortEdges

/-! A client uses the statement in the original interval notation.
The first coordinate has the specified computation for any syntax. -/
namespace RSTT.FlatParameters.Derivation.ShortEdges.Client
open TT TT.Form

def target (a : Form) := Form.sum (TT.dsections a) fun f =>
  Form.sum (arr I (app a hi)) fun g => eq (app f hi) (app g lo)
def second (t : Form) := lam I fun j => TT.app₂ (app t hi) j (app (constant .leTop) j)
def compare (t : Form) := binary .ap (TT.app₂ t hi lo) Seam.compareOrder
def shorter (a : Form) := lam (TT.dtriangle a) fun t =>
  let rest := Form.sum (arr I (app a hi)) fun g => eq (app (TT.side t) hi) (app g lo)
  pair (target a) (TT.side t) (pair rest (second t) (compare t))
def requested := all (arr I (U 0)) fun a =>
  arr (Triangle.innerOn (lam TT.simplex fun z => app a (fst z)))
    (isEquiv (TT.dtriangle a) (target a) (shorter a))

example (Γ : Env) : Judges (Γ.lock LICS.Mode.flat) proof (requested 0) := proofTyped _

example (a t : Form) (n : Nat) : Conv (fst (app (shorter a) t) n)
    (fst (app (TT.toBoundary a) t) n) := firstβAt a t n

example : Conv (fst (snd (app (shorter (free 0)) (free 1))) 2)
    (second (free 1) 2) := by
  exact .trans (.one (.trans (.one .beta) .snd)) .fst

example : Conv (snd (snd (app (shorter (free 0)) (free 1))) 2)
    (compare (free 1) 2) := by
  exact .trans (.one (.trans (.one .beta) .snd)) .snd
end RSTT.FlatParameters.Derivation.ShortEdges.Client
