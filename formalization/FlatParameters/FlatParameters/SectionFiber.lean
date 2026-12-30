import FlatParameters.FromRight
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open Script

def sectionBody (i : Nat) := lam (spanType i) fun span =>
  lam (fromLeftType i) fun l => lam (fromRightType i) fun r =>
  lam (U i) fun x => lam (U i) fun a => lam (U i) fun b =>
  lam (arr a b) fun f => lam (arr x b) fun g =>
  let left := sections x a f g
  let right := fiberT (arr x a) (post x a f) g
  let common := spanMiddle x a f g
  let get := fun w => app (app (app (app (app w x) a) b) f) g
  app (app (app (app (app span left) right) common) (get l)) (get r)

def sectionInputs (i : Nat) := arr (spanType i) (arr (fromLeftType i)
  (arr (fromRightType i) (sectionType i)))

theorem sectionBodyTyped :
    Every .empty (sectionBody 0).read (sectionInputs 0).read :=
  verified (t := sectionBody 0) (a := sectionInputs 0) 80 (by unfold derivable; decide +kernel)

def sectionProof (i : Nat) :=
  Expr.two .app (evaluate (shift i (sectionBody 0).read) (spanBodyProof i) (leftSide i))
    (rightSide i)

theorem sectionTyped (Γ : Env) (i : Nat) : Judges Γ (sectionProof i) (sectionType i).read := by
  have t : Judges Γ (shift i (sectionBody 0).read) ((spanType i).read.fn
      ((fromLeftType i).read.fn ((fromRightType i).read.fn (sectionType i).read))) :=
    sectionBodyTyped.closed i Γ
  exact ((t.applyFn (spanBodyTyped Γ i)).applyFn (leftSideTyped Γ i)).applyFn (rightSideTyped Γ i)

end RSTT.FlatParameters.Derivation
