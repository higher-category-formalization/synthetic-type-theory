import FlatParameters.InductiveSignatures

/-! The sum eliminator returns a section with its two boundary values.
Truncation eliminates into proposition-valued families. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace Other
open TT.Form TT.Induction

def sumData (_i : Nat) (p a b d : Form) :=
  let z := app (app p a) b
  prod (side a (fst z) d) (side b (fst (snd z)) d)
def sumCase (i : Nat) (bind : Form → (Form → Form) → Form)
    (body : Form → Form → Form → Form → Form → Form) :=
  bind (coproduct i) fun p => bind (U i) fun a => bind (U i) fun b =>
    bind (arr (binary .sum a b) (U i)) fun d =>
      bind (sumData i p a b d) (body p a b d)

def onSum (p a b d v : Form) := fst (app (app (snd (snd (app (app p a) b))) d) v)
def sumTerm (i : Nat) := sumCase i lam onSum
def sumType (i : Nat) := sumCase i all fun p a b d v =>
  let z := app (app p a) b
  let t := sections (binary .sum a b) d
  Form.fiber t (lam t fun h => pair (sumData i p a b d)
    (restrictTo a (fst z) h) (restrictTo b (fst (snd z)) h)) v

def truncCase (i : Nat) (bind : Form → (Form → Form) → Form)
    (body : Form → Form → Form → Form → Form → Form) :=
  bind (truncation i) fun p => bind (U i) fun a =>
    let t := unary .trunc a
    bind (arr t (U i)) fun d => bind (all t fun x => mere (app d x)) fun z =>
      bind (side a (fst (app p a)) d) (body p a d z)

def truncTerm (i : Nat) := truncCase i lam fun p a d z v =>
  fst (app (app (app (snd (snd (app p a))) d) z) v)
def truncType (i : Nat) := truncCase i all fun p a d _ v =>
  let t := sections (unary .trunc a) d
  Form.fiber t (lam t (restrictTo a (fst (app p a)))) v


theorem sumChecked :
    Every .empty (sumTerm 0 0) (sumType 0 0) :=
  validate (by unfold accepts; decide +kernel)

def sumBody (i : Nat) :=
  let b := sumType i 0
  match b with
  | .bind .pi _ t => Expr.subst 0 (.basic (.sumElim i)) t
  | _ => b

theorem sumOperation (Γ : Env) (i : Nat) :
    Judges Γ (.two .app (shift i (sumTerm 0 0)) (.basic (.sumElim i))) (sumBody i) :=
  (sumChecked.closed i Γ).app (.basic (.sumElim i))

theorem truncChecked :
    Every .empty (truncTerm 0 0) (truncType 0 0) :=
  validate (by unfold accepts; decide +kernel)

def truncBody (i : Nat) :=
  let b := truncType i 0
  match b with
  | .bind .pi _ t => Expr.subst 0 (.basic (.truncElim i)) t
  | _ => b

theorem truncOperation (Γ : Env) (i : Nat) :
    Judges Γ (.two .app (shift i (truncTerm 0 0)) (.basic (.truncElim i))) (truncBody i) :=
  (truncChecked.closed i Γ).app (.basic (.truncElim i))

end Other
end RSTT.FlatParameters.Derivation
