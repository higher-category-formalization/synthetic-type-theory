import FlatParameters.HomPairApplication

/-! Two presentations of the hom type for an arbitrary type in Uₙ.
Both presentations retain the path data at source and target. -/
namespace RSTT.FlatParameters.Derivation.HomEndpoints
open TT
set_option maxRecDepth 30000
set_option maxHeartbeats 5500000

open General (endpoint constraints sub_endpoint sub_constraints)

def lo := Expr.basic .lo
def hi := Expr.basic .hi
def atEnd (x j : Expr) := Expr.bind .lam x.power (.two .app (.var 0) (j.wk 0))
def eval (x : Expr) := Expr.bind .lam x.power
  (endpoint (x.wk 0) (.two .app (.var 0) lo) (.two .app (.var 0) hi))

def joint (x a b : Expr) := fiber x.power (eval x) (endpoint x a b)
def separate (x a b : Expr) := Expr.bind .sigma x.power
  (constraints (.two .app (.var 0) lo) (.two .app (.var 0) hi) (a.wk 0) (b.wk 0))
def comparison (n : Nat) (x a b : Expr) :=
  General.compareOp n x.power x (atEnd x lo) (atEnd x hi) a b

theorem sub_eval (s : Sub) (x : Expr) : sub s (eval x) = eval (sub s x) := by
  simp only [eval,Expr.power,sub,sub_fn,sub_endpoint,sub_wk]; rfl
theorem sub_joint (s : Sub) (x a b : Expr) :
    sub s (joint x a b) = joint (sub s x) (sub s a) (sub s b) := by
  rw [joint,sub_fiber,sub_eval,sub_endpoint,Expr.power,sub_fn]; rfl
theorem sub_separate (s : Sub) (x a b : Expr) :
    sub s (separate x a b) = separate (sub s x) (sub s a) (sub s b) := by
  simp only [separate,Expr.power,sub,sub_fn,sub_constraints,sub_wk]; rfl

variable {Γ : Env} {n : Nat} {x a b j : Expr}

theorem powerTyped (hx : Judges Γ x (.univ n)) : Judges Γ x.power (.univ n) := by
  simpa only [Expr.power,Nat.zero_max] using (Judges.basic .interval).fn hx
theorem endpointTyped (hx : Judges Γ x (.univ n)) (ha : Judges Γ a x) (hb : Judges Γ b x) :
    Judges Γ (endpoint x a b) (Products.pairOf x x) := by
  refine .pack (Products.pairTyped hx hx) ha ?_
  rw [Expr.sub_wk]; exact hb
theorem atEndTyped (hx : Judges Γ x (.univ n)) (hj : Judges Γ j (.basic .interval)) :
    Judges Γ (atEnd x j) (x.power.fn x) := by
  have t := Judges.here (Γ:=Γ) (a:=x.power)
  rw [wk_power] at t
  exact .lam (powerTyped hx) (t.applyFn (hj.wk _))
theorem evalTyped (hx : Judges Γ x (.univ n)) : Judges Γ (eval x) (x.power.fn (Products.pairOf x x)) := by
  have t := Judges.here (Γ:=Γ) (a:=x.power)
  rw [wk_power] at t
  rw [Expr.fn,wk_subst,Products.sub_pairOf,← wk_subst]
  exact .lam (powerTyped hx) (endpointTyped (hx.wk _) (t.applyFn (.basic .lo)) (t.applyFn (.basic .hi)))

section
variable (hx : Judges Γ x (.univ n)) (ha : Judges Γ a x) (hb : Judges Γ b x)
include hx ha hb

theorem jointTyped : Judges Γ (joint x a b) (.univ n) := by
  simpa only [joint,Nat.max_self] using fiberTyped (powerTyped hx) (Products.pairTyped hx hx)
    (evalTyped hx) (endpointTyped hx ha hb)

theorem separateTyped : Judges Γ (separate x a b) (.univ n) := by
  have t := Judges.here (Γ:=Γ) (a:=x.power)
  rw [wk_power] at t
  have l := Judges.ident (hx.wk _) (t.applyFn (.basic .lo)) (ha.wk _)
  have r := Judges.ident (hx.wk _) (t.applyFn (.basic .hi)) (hb.wk _)
  simpa only [separate,constraints,lo,hi,Nat.max_self] using Judges.sigma (powerTyped hx) (Products.pairTyped l r)
end

theorem evalBeta (x d : Expr) : Conv (.two .app (eval x) d)
    (endpoint x (.two .app d lo) (.two .app d hi)) := by
  apply Conv.trans .beta
  rw [← sub_replace,sub_endpoint,sub_replace,Expr.sub_wk]
  exact .refl _

theorem sameJoint (x a b : Expr) :
    Conv (General.same x.power x (atEnd x lo) (atEnd x hi) a b) (joint x a b) := by
  apply Conv.bind (.refl _)
  rw [wk_subst (eval _),sub_eval,← wk_subst, wk_subst (endpoint x a b),sub_endpoint,
    ← wk_subst,← wk_subst,← wk_subst]
  exact .two (.trans (.pack (.refl _) .beta .beta) (evalBeta _ _).symm) (.refl _)

theorem eachSeparate (x a b : Expr) :
    Conv (General.each x.power (atEnd x lo) (atEnd x hi) a b) (separate x a b) :=
  .bind (.refl _) (Products.pairCongr (.two .beta (.refl _)) (.two .beta (.refl _)))

theorem comparisonTyped (hx : Judges Γ x (.univ n)) (ha : Judges Γ a x) (hb : Judges Γ b x) :
    Judges Γ (comparison n x a b) (equivType (joint x a b) (separate x a b)) := by
  have h := General.compareTyped (powerTyped hx) hx
    (atEndTyped hx (.basic .lo)) (atEndTyped hx (.basic .hi)) ha hb
  exact h.conv (Canonical.equivTyped (jointTyped hx ha hb) (separateTyped hx ha hb))
    (equivCongr (sameJoint x a b) (eachSeparate x a b))

end RSTT.FlatParameters.Derivation.HomEndpoints
