import FlatParameters.Products
import FlatParameters.AtProjection

/-! Compare a projection fiber with its constant value. -/
namespace RSTT.FlatParameters.Products
open TT
variable {Γ : Env} {a b y : Expr} {i : Nat}

def constant (a b : Expr) := Expr.bind .lam a (b.wk 0)
def firstOf (a b : Expr) := Expr.bind .lam (pairOf a b) (.one .fst (.var 0))
def slice (a b y : Expr) := fiber (pairOf a b) (firstOf a b) y

theorem wk_pairOf (a b : Expr) : (pairOf a b).wk 0 = pairOf (a.wk 0) (b.wk 0) := by
  simp only [wk_subst,sub_pairOf]

theorem wk_firstOf (a b : Expr) : (firstOf a b).wk 0 = firstOf (a.wk 0) (b.wk 0) := by
  rw [firstOf,Expr.wk,wk_pairOf]; rfl

theorem presentation (a b : Expr) :
    Conv (Display.total a (constant a b)) (pairOf a b) :=
  .bind (.refl _) (Ext.familyBeta _ _)

theorem sliceConversion (a b y : Expr) :
    Conv (Display.over a (constant a b) y) (slice a b y) := by
  have u : Conv (Display.fst a (constant a b)) (firstOf a b) :=
    .bind (presentation a b) (.refl _)
  have e := convFeed (presentation a b) u (fiber (.var 1) (.var 0) (shift2 y))
  simp only [sub_fiber,sub,feed0,feed1,feed2] at e
  exact e

def enter (i : Nat) (a b y : Expr) := Display.pointComparison i i a (constant a b) y

section
variable (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ i))
include ha hb

theorem sameTyped : Judges Γ (pairOf a b) (.univ i) := by
  simpa only [Nat.max_self] using pairTyped ha hb

theorem firstOfTyped : Judges Γ (firstOf a b) ((pairOf a b).fn a) := by
  apply Judges.lam (sameTyped ha hb)
  have v := Judges.here (Γ:=Γ) (a:=pairOf a b)
  rw [wk_pairOf] at v
  exact .fst v

theorem sliceTyped (hy : Judges Γ y a) : Judges Γ (slice a b y) (.univ i) := by
  simpa only [Nat.max_self,slice] using fiberTyped (sameTyped ha hb) ha (firstOfTyped ha hb) hy

theorem enterTyped (hy : Judges Γ y a) :
    Judges Γ (enter i a b y) (equivType b (slice a b y)) := by
  have p : Judges Γ (constant a b) (a.fn (.univ i)) := .lam ha (hb.wk a)
  refine (Display.pointComparisonTyped ha p hy).conv (equivTyped hb (sliceTyped ha hb hy))
    (equivCongr ?_ (sliceConversion a b y))
  apply Conv.trans .beta
  rw [Expr.sub_wk]; exact .refl _

end
end RSTT.FlatParameters.Products
