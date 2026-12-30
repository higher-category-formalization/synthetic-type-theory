import FlatParameters.RhoIndex

/-! Transport an ordered pair and a witness of a binary relation, allowing both entries to vary. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

namespace Outer

def relation (a p : Script) := sig a fun x => sig a fun y => bin p x y
def domain (n : Nat) (a : Script) := arr a (arr a (U n))
def raised (a f q : Script) := lam a fun x => lam a fun y => bin q (app f x) (app f y)
def maps (a p r : Script) := piT a fun x => eachMap a (app p x) (app r x)
def laws (a p r h : Script) := piT a fun x => eachEquiv a (app p x) (app r x) (app h x)
def changeBoth (a b f p q h : Script) := lam (relation a p) fun z =>
  let x := fst z
  let y := fst (snd z)
  pair (relation b q) (app f x)
    (pair (sig b fun v => bin q (app f x) v) (app f y) (app (bin h x y) (snd (snd z))))
def bothData (n : Nat) (bind : Script → (Script → Script) → Script)
    (body : Script → Script → Script → Script → Script → Script → Script) :=
  bind (U n) fun a => bind (U n) fun b => bind (arr a b) fun f =>
  bind (domain n a) fun p => bind (domain n b) fun q =>
  bind (maps a p (raised a f q)) (body a b f p q)
def relationType (n : Nat) := bothData n piT fun a b f p q h =>
  arr (eqv a b f) (arr (laws a p (raised a f q) h)
    (eqv (relation a p) (relation b q) (changeBoth a b f p q h)))
def via (v a b f p q h u k : Script) := app (bin (act v a b f p q) h u) k
def relabel (n : Nat) := lam (indexType n) fun move =>
  bothData n lam fun a b f p q h => lam (eqv a b f) fun u =>
  lam (laws a p (raised a f q) h) fun k =>
    let src := lam a fun x => full a (app p x)
    let tgt := lam b fun z => full b (app q z)
    let update := lam a fun x => mapSum a b f (app p x) (app q (app f x)) (app h x)
    let along := lam a fun x => via move a b f (app p x) (app q (app f x)) (app h x) u (app k x)
    via move a b f src tgt update u along
def relationArgs (n : Nat) := arr (indexType n) (relationType n)
theorem relationChecked : Every .empty (relabel 0).read (relationArgs 0).read :=
  verified (t := relabel 0) (a := relationArgs 0) 125 (by unfold derivable; decide +kernel)
def relationProof (n : Nat) := Expr.two .app (shift n (relabel 0).read) (reindex n)
theorem relationTyped0 (Γ : Env) : Judges Γ (relationProof 0) (relationType 0).read :=
  (relationChecked.closed 0 Γ).app (reindexTyped0 Γ)
theorem relationTyped1 (Γ : Env) : Judges Γ (relationProof 1) (relationType 1).read :=
  (relationChecked.closed 1 Γ).app (reindexTyped1 Γ)
end Outer
end RSTT.FlatParameters.Derivation.Promotion.Rho
