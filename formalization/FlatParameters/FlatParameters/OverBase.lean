import FlatParameters.ByFibers

/-! A specified map over the base between two embeddings is invertible
when corresponding fibers are equivalent. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

open Script

def isSubtype (a c f : Script) := piT c fun z =>
  let s := fiberT a f z
  piT s fun u => piT s (path u)
def commutes (a f g k : Script) := piT a fun x => path (app g (app k x)) (app f x)
def subTypeRule (i : Nat) := piT (U i) fun a => piT (U i) fun b => piT (U i) fun c =>
  piT (arr a c) fun f => piT (arr b c) fun g => piT (arr a b) fun k =>
  arr (isSubtype a c f) (arr (isSubtype b c g) (arr (compareAll a b c f g)
    (arr (commutes a f g k) (eqv a b k))))
def subTypeInputs (i : Nat) := arr (qinvType i) (subTypeRule i)

def selfIn (a f x : Script) := pair (fiberT a f (app f x)) x (refl (app f x))
def inSource (b g e y : Script) := select (snd (app e (app g y))) (selfIn b g y)

def onSource (i : Nat) (a b c f g k u e h : Script) := lam a fun x =>
  let y := app k x
  let d := app g y
  let w := fiberT a f d
  let z := pair w x (reversePath i c d (app f x) (app h x))
  ap (lam w fst) (app (app (app u d) (inSource b g e y)) z)

def onTarget (i : Nat) (b c f g k v e h : Script) := lam b fun y =>
  let s := inSource b g e y
  let x := fst s
  let w := fiberT b g (app g y)
  let p := joinPath i c (app g (app k x)) (app f x) (app g y) (app h x) (snd s)
  let z := pair w (app k x) p
  ap (lam w fst) (app (app (app v (app g y)) z) (selfIn b g y))

def subtypeBody (i : Nat) := lam (qinvType i) fun convert =>
  lam (U i) fun a => lam (U i) fun b => lam (U i) fun c =>
  lam (arr a c) fun f => lam (arr b c) fun g => lam (arr a b) fun k =>
  lam (isSubtype a c f) fun u => lam (isSubtype b c g) fun v =>
  lam (compareAll a b c f g) fun e => lam (commutes a f g k) fun h =>
    let inv := lam b fun y => fst (inSource b g e y)
    let r := app (app (app (app convert a) b) k) inv
    app (app r (onSource i a b c f g k u e h)) (onTarget i b c f g k v e h)

theorem subtypeBodyTyped :
    Every .empty (subtypeBody 0).read (subTypeInputs 0).read :=
  verified (t := subtypeBody 0) (a := subTypeInputs 0) 80 (by unfold derivable; decide +kernel)

def subProof (i : Nat) :=
  Expr.two .app (shift i (subtypeBody 0).read) (qinvRule i).read

theorem subProofTyped (Γ : Env) (i : Nat) : Judges Γ (subProof i) (subTypeRule i).read := by
  have t : Judges Γ (shift i (subtypeBody 0).read) ((qinvType i).read.fn
      (subTypeRule i).read) := subtypeBodyTyped.closed i Γ
  exact t.applyFn (qinv Γ i)

end RSTT.FlatParameters.Derivation
