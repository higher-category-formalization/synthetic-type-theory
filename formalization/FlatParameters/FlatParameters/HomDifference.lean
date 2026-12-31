import FlatParameters.HomPathInduction

/-! Compare two paths to a common endpoint. Backward transport fixes
reflexivity and recovers the original path after concatenation. -/
namespace RSTT.FlatParameters.Derivation.HomLocality
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 3000
namespace Difference

def diff (n : Nat) (t x y z p q : Form) :=
  let motive := lam t fun w => lam (eq y w) fun _ => arr (eq x w) (eq x y)
  app (induction n t y motive (lam (eq x y) id) z q) p

def same (n : Nat) := all (U n) fun t => all t fun x => all t fun z =>
  all (eq x z) fun p => eq (diff n t x x z p p) (refl x)
def sameBody (n : Nat) := lam (U n) fun t => lam t fun x => lam t fun z =>
  lam (eq x z) fun p =>
    let m := lam t fun y => lam (eq x y) fun q => eq (diff n t x x y q q) (refl x)
    induction n t x m (refl (refl x)) z p
theorem sameChecked : Every .empty (sameBody 0 0) (same 0 0) :=
  validate (by unfold accepts; decide +kernel)

def afterDiff (n : Nat) (t x y z p q : Form) :=
  eq (chain n t x y z (diff n t x y z p q) q) p
def returnType (n : Nat) := all (U n) fun t => all t fun x => all t fun y => all t fun z =>
  all (eq y z) fun q => all (eq x z) fun p => afterDiff n t x y z p q
def returnBody (n : Nat) := lam (U n) fun t => lam t fun x => lam t fun y => lam t fun z =>
  lam (eq y z) fun q =>
    let m := lam t fun w => lam (eq y w) fun r => all (eq x w) fun p => afterDiff n t x y w p r
    induction n t y m (lam (eq x y) refl) z q
theorem returnChecked : Every .empty (returnBody 0 0) (returnType 0 0) :=
  validate (by unfold accepts; decide +kernel)

def criterion (n : Nat) (t x y z p q h : Form) := eq h (diff n t x y z p q)
def deduceType (n : Nat) := all (U n) fun t => all t fun x => all t fun z =>
  all (eq x z) fun p => all (eq x z) fun q =>
    arr (criterion n t x x z p q (refl x)) (eq q p)
def deduce (n : Nat) := lam (returnType n) fun d => lam (U n) fun t =>
  lam t fun x => lam t fun z => lam (eq x z) fun p => lam (eq x z) fun q =>
  lam (criterion n t x x z p q (refl x)) fun h =>
    let u := chain n t x x z (refl x) q
    let v := chain n t x x z (diff n t x x z p q) q
    let w := eq x z
    let unit := induction n t x
      (lam t fun y => lam (eq x y) fun k => eq k (chain n t x x y (refl x) k))
      (refl (refl x)) z q
    let a := ap (lam (eq x x) fun k => chain n t x x z k q) h
    chain n w q v p (chain n w q u v unit a) (six d t x x z q p)

def deduceArgs (n : Nat) := arr (returnType n) (deduceType n)
theorem deduceChecked : Every .empty (deduce 0 0) (deduceArgs 0 0) :=
  validate (by unfold accepts; decide +kernel)
def deduceOp := Expr.two .app (deduce 0 0) (returnBody 0 0)
theorem deduceTyped (Γ : Env) (n : Nat) :
    Judges Γ (shift n deduceOp) (deduceType n 0) :=
  (deduceChecked.app returnChecked).closed n Γ

end Difference
end RSTT.FlatParameters.Derivation.HomLocality
