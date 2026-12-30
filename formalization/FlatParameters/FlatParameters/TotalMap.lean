import FlatParameters.QinvRule

/-! Taking the total of a pointwise equivalence. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

open Script
def totalAct (a p q k : Script) := lam (sig a (app p)) fun z =>
  pair (sig a (app q)) (fst z) (app (app k (fst z)) (snd z))

def eachMap (a p q : Script) := piT a fun x => arr (app p x) (app q x)
def eachLaw (a p k l : Script) := piT a fun x => triangles (app p x) (app l x) (app k x)
def eachEquiv (a p q k : Script) :=
  piT a fun x => eqv (app p x) (app q x) (app k x)

def totalLawType (i : Nat) := piT (U i) fun a =>
  piT (arr a (U i)) fun p => piT (arr a (U i)) fun q =>
  piT (eachMap a p q) fun k => piT (eachMap a q p) fun l =>
  arr (eachLaw a p k l) (triangles (sig a (app p)) (totalAct a q p l) (totalAct a p q k))

def totalLaw (i : Nat) := lam (U i) fun a =>
  lam (arr a (U i)) fun p => lam (arr a (U i)) fun q =>
  lam (eachMap a p q) fun k => lam (eachMap a q p) fun l =>
  lam (eachLaw a p k l) fun h =>
  let s := sig a (app p)
  let f := totalAct a p q k
  let g := totalAct a q p l
  lam s fun z =>
    split z (lam s fun w => path (app g (app f w)) w) (lam a fun x =>
      lam (app p x) fun v =>
        ap (lam (app p x) (pair s x)) (app (app h x) v))

def select (h y : Script) := fst (fst (app h y))
def selectedLeft (a f h x : Script) :=
  ap (lam (fiberT a f (app f x)) fst)
    (app (snd (app h (app f x))) (pair (fiberT a f (app f x)) x (refl (app f x))))
def totalType (i : Nat) := piT (U i) fun a =>
  piT (arr a (U i)) fun p => piT (arr a (U i)) fun q =>
  piT (eachMap a p q) fun k => arr (eachEquiv a p q k)
    (eqv (sig a (app p)) (sig a (app q)) (totalAct a p q k))

def totalBody (i : Nat) := lam (totalLawType i) fun law => lam (qinvType i) fun qinv =>
  lam (U i) fun a => lam (arr a (U i)) fun p => lam (arr a (U i)) fun q =>
  lam (eachMap a p q) fun k => lam (eachEquiv a p q k) fun h =>
  let l := lam a fun x => lam (app q x) (select (app h x))
  let left := lam a fun x => lam (app p x) (selectedLeft (app p x) (app k x) (app h x))
  let right := lam a fun x => lam (app q x) fun y => snd (fst (app (app h x) y))
  let run := fun r s u v w => app (app (app (app (app (app law a) r) s) u) v) w
  let result := app (app (app (app qinv (sig a (app p))) (sig a (app q)))
    (totalAct a p q k)) (totalAct a q p l)
  app (app result (run p q k l left)) (run q p l k right)

def totalInputs (i : Nat) := arr (totalLawType i) (arr (qinvType i) (totalType i))

theorem totalLawTyped :
    Every .empty (totalLaw 0).read (totalLawType 0).read :=
  verified (t := totalLaw 0) (a := totalLawType 0) 80 (by unfold derivable; decide +kernel)
theorem totalBodyTyped :
    Every .empty (totalBody 0).read (totalInputs 0).read :=
  verified (t := totalBody 0) (a := totalInputs 0) 80 (by unfold derivable; decide +kernel)

def totalAux := app (totalBody 0) (totalLaw 0)
def totalProof (i : Nat) := Expr.two .app (shift i totalAux.read) (qinvRule i).read

theorem totalTyped (Γ : Env) (i : Nat) : Judges Γ (totalProof i) (totalType i).read := by
  have t : Judges Γ (shift i totalAux.read) ((qinvType i).read.fn (totalType i).read) :=
    (totalBodyTyped.app totalLawTyped).closed i Γ
  exact t.applyFn (qinv Γ i)

end RSTT.FlatParameters.Derivation
