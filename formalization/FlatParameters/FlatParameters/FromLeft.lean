import FlatParameters.SpanParts
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

open Script

def sections (x a f g : Script) := piT x fun t => fiberT a f (app g t)

def sectionType (i : Nat) := piT (U i) fun x => piT (U i) fun a => piT (U i) fun b =>
  piT (arr a b) fun f => piT (arr x b) fun g =>
    equiv (sections x a f g) (fiberT (arr x a) (post x a f) g)

def spanMiddle (x a f g : Script) :=
  sig (arr x a) fun s => hom x (app (post x a f) s) g

def atSection (i : Nat) (m : Script → Script → Script → Script → Script) :=
  piT (U i) fun x => piT (U i) fun a => piT (U i) fun b =>
    piT (arr a b) fun f => piT (arr x b) fun g => m x a f g

def fromLeftType (i : Nat) := atSection i fun x a f g =>
  equiv (sections x a f g) (spanMiddle x a f g)
def fromRightType (i : Nat) := atSection i fun x a f g =>
  equiv (fiberT (arr x a) (post x a f) g) (spanMiddle x a f g)

def fromLeft (i : Nat) := lam (choicePackedType i) fun ch =>
  lam (U i) fun x => lam (U i) fun a => lam (U i) fun b =>
  lam (arr a b) fun f => lam (arr x b) fun g =>
  let p := lam x fun _ => a
  let q := lam x fun t => lam a fun u => path (app f u) (app g t)
  app (app (app ch x) p) q

def fromLeftInputs (i : Nat) := arr (choicePackedType i) (fromLeftType i)
theorem fromLeftTyped :
    Every .empty (fromLeft 0).read (fromLeftInputs 0).read :=
  verified (t := fromLeft 0) (a := fromLeftInputs 0) 80 (by unfold derivable; decide +kernel)

def leftSide (i : Nat) := Expr.two .app (shift i (fromLeft 0).read) (choicePackedProof i)
theorem leftSideTyped (Γ : Env) (i : Nat) :
    Judges Γ (leftSide i) (fromLeftType i).read := by
  have t : Judges Γ (shift i (fromLeft 0).read)
      ((choicePackedType i).read.fn (fromLeftType i).read) := fromLeftTyped.closed i Γ
  exact t.applyFn (choicePackedTyped Γ i)

end RSTT.FlatParameters.Derivation
