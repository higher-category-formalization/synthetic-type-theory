import FlatParameters.ArrowOutgoing

/-! Exchange two displayed values over the same point without truncating either one. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Arrow
open Script Sorting

def outer (x d p : Script) := sig (total x d) fun z => app p (fst z)
def flip (x d p : Script) := lam (outer x d p) fun w =>
  pair (outer x p d) (pair (total x p) (fst (fst w)) (snd w)) (snd (fst w))
def twice (x d p : Script) :=
  let s := outer x d p
  let a := total x d
  let l := flip x d p
  let r := flip x p d
  let m := fun w => path (app r (app l w)) w
  let row := fun z => piT (app p (fst z)) fun h => m (pair s z h)
  lam s fun w => split w (lam s m) (lam a fun z =>
    split z (lam a row) (lam x fun v => lam (app d v) fun y => lam (app p v) fun h =>
      refl (pair s (pair a v y) h)))
def flipType (n : Nat) := piT (U n) fun x => piT (arr x (U n)) fun d =>
  piT (arr x (U n)) fun p => eqv (outer x d p) (outer x p d) (flip x d p)
def flipBody (n : Nat) := lam (qinvType n) fun qi =>
  lam (U n) fun x => lam (arr x (U n)) fun d => lam (arr x (U n)) fun p =>
    let m := bin (bin qi (outer x d p) (outer x p d)) (flip x d p) (flip x p d)
    bin m (twice x d p) (twice x p d)
def flipInputs (n : Nat) := arr (qinvType n) (flipType n)
theorem flipBodyTyped : Every .empty (flipBody 0).read (flipInputs 0).read :=
  verified (t := flipBody 0) (a := flipInputs 0) 80 (by unfold derivable; decide +kernel)


def flipOp := Expr.two .app (shift 0 (flipBody 0).read) (qinvRule 0).read
theorem flipTyped (Γ : Env) : Judges Γ flipOp (flipType 0).read := by
  have k : Judges Γ (shift 0 (flipBody 0).read)
      ((qinvType 0).read.fn (flipType 0).read) := flipBodyTyped.closed 0 Γ
  exact k.applyFn (qinv Γ 0)
end Arrow
end RSTT.FlatParameters.Derivation
