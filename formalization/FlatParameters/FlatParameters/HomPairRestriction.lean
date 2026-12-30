import FlatParameters.HomPairPaths

/-! Compare one equation on the ordered pair to two independent endpoint
paths over each point of an arbitrary domain. -/
namespace RSTT.FlatParameters.Derivation.HomEndpoints
open TT
set_option maxRecDepth 30000
set_option maxHeartbeats 5500000
namespace Paths
open Script

def inputs (i : Nat) (bind : Script → (Script → Script) → Script)
    (result : Script → Script → Script → Script → Script → Script → Script) :=
  bind (U i) fun s => bind (U i) fun x => bind (arr s x) fun l =>
  bind (arr s x) fun r => bind x fun a => bind x (result s x l r a)

def joint (s x l r a b : Script) :=
  lam s fun z => together x (app l z) (app r z) a b
def individual (s l r a b : Script) :=
  lam s fun z => separate (app l z) (app r z) a b
def act (i : Nat) (s x l r a b : Script) :=
  lam s fun z => decode i x (app l z) (app r z) a b
def left (s x l r a b : Script) := sig s fun z => together x (app l z) (app r z) a b
def right (s l r a b : Script) := sig s fun z => separate (app l z) (app r z) a b
def both (i : Nat) := inputs i piT fun s x l r a b =>
  equiv (left s x l r a b) (right s l r a b)

def bothBody (i : Nat) := lam (pathType i) fun u => lam (totalType i) fun t =>
  inputs i lam fun s x l r a b =>
  let h := lam s fun z => app (app (app (app (app u x) (app l z)) (app r z)) a) b
  let p := joint s x l r a b
  let q := individual s l r a b
  let f := act i s x l r a b
  let k := app (app (app (app (app t s) p) q) f) h
  pair (equiv (left s x l r a b) (right s l r a b)) (totalAct s p q f) k

def bothArgs (i : Nat) := arr (pathType i) (arr (totalType i) (both i))
theorem bothChecked : Every .empty (bothBody 0).read (bothArgs 0).read :=
  verified (t:=bothBody 0) (a:=bothArgs 0) 90 (by unfold derivable; decide +kernel)
def bothOp (i : Nat) :=
  evaluate (shift i (bothBody 0).read) (shift i pathOp.read) (totalProof i)
theorem bothTyped (Γ : Env) (n : Nat) : Judges Γ (bothOp n) (both n).read := by
  have h : Judges Γ (shift n (bothBody 0).read) (bothArgs n).read := bothChecked.closed n Γ
  exact (h.app (pathTyped Γ n)).app (totalTyped Γ n)

end Paths
end RSTT.FlatParameters.Derivation.HomEndpoints
