import FlatParameters.MatchingDistribute
import FlatParameters.FactorCompose
import FlatParameters.DecoratedContraction
import FlatParameters.TotalMap
import FlatParameters.GluingInnerCut

/-! A map of displayed sums over an equivalence is an
equivalence if its components are. -/

namespace RSTT.FlatParameters.Derivation.Matching
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

def sigma (a p : Form) := Form.sum a (app p)
def allMaps (a p q : Form) := all a fun x => arr (app p x) (app q x)
def over (a p q k : Form) := lam (sigma a p) fun z =>
  pair (sigma a q) (fst z) (two k (fst z) (snd z))
def atEach (a p q k : Form) := all a fun x => isEquiv (app p x) (app q x) (app k x)
def totalOn := all (U 0) fun a => all (arr a (U 0)) fun p =>
  all (arr a (U 0)) fun q => all (allMaps a p q) fun k =>
    arr (atEach a p q k) (isEquiv (sigma a p) (sigma a q) (over a p q k))

def fromBase (a f q : Form) := Form.sum a fun x => app q (app f x)
def change (a b f q : Form) := lam (fromBase a f q) fun z =>
  pair (sigma b q) (app f (fst z)) (snd z)
def lift := all (U 0) fun a => all (U 0) fun b => all (arr a b) fun f =>
  all (arr b (U 0)) fun q => all (sigma b q) fun z =>
    arr (contr (Form.fiber a f (fst z))) (contr (Form.fiber (fromBase a f q) (change a b f q) z))
def composite := all (U 0) fun a => all (U 0) fun b => all (U 0) fun c =>
  all (arr a b) fun f => all (arr b c) fun g =>
    arr (isEquiv a b f) (arr (isEquiv b c g) (isEquiv a c (compose a g f)))

theorem totalReady (Γ : Env) : Judges Γ (totalProof 0) (totalOn 0) := totalTyped Γ 0
theorem liftReady : Every .empty Vertical.liftProof.read (lift 0) := Vertical.liftTyped
theorem compositeReady (Γ : Env) : Judges Γ Factor.composite (composite 0) := Factor.compositeTyped Γ

def along (a f q : Form) := lam a fun x => app q (app f x)
def blocks (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun a => k (U 0) fun b => k (arr a b) fun f =>
  k (arr a (U 0)) fun p => k (arr b (U 0)) fun q =>
    k (allMaps a p (along a f q)) (body a b f p q)

def piece (a b f p q h : Form) := lam (sigma a p) fun z =>
  pair (sigma b q) (app f (fst z)) (two h (fst z) (snd z))

def totalBody := lam totalOn fun tot => lam lift fun move => lam composite fun cmp =>
  blocks lam fun a b f p q h =>
  lam (isEquiv a b f) fun e => lam (atEach a p (along a f q) h) fun d =>
    let u := along a f q
    let l := five tot a p u h d
    let r := lam (sigma b q) fun z => six move a b f q z (app e (fst z))
    let t := five cmp (sigma a p) (fromBase a f q) (sigma b q)
      (over a p u h) (change a b f q)
    two t l r
def totalGoal := blocks all fun a b f p q h =>
  arr (isEquiv a b f) (arr (atEach a p (along a f q) h)
    (isEquiv (sigma a p) (sigma b q) (piece a b f p q h)))
def totalArgs := arr totalOn (arr lift (arr composite totalGoal))
theorem totalChecked : Every .empty (totalBody 0) (totalArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def combinedOp := Expr.two .app (evaluate (totalBody 0) (totalProof 0) Vertical.liftProof.read)
  Factor.composite
theorem combinedTyped (Γ : Env) : Judges Γ combinedOp (totalGoal 0) := by
  have t : Judges Γ (totalBody 0) (totalArgs 0) := totalChecked.closed 0 Γ
  have h : Judges Γ Vertical.liftProof.read (lift 0) := liftReady.closed 0 Γ
  exact ((t.app (totalReady Γ)).app h).app (compositeReady Γ)

end RSTT.FlatParameters.Derivation.Matching
