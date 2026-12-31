import FlatParameters.Triangle39Shift

/-! Path induction proves that transport between small fibers is invertible. Its open instantiation is the pointwise comparison used along the top edge. -/
namespace RSTT.FlatParameters.Derivation.Triangle39
open TT
open RelativeGluing (Product sub_Product productTyped)
open Triangle (I shape first second shapeTyped)
set_option maxRecDepth 32000
set_option maxHeartbeats 3400000
set_option pp.maxSteps 1500
variable {Γ : Env} {x u a b i j z t p : Expr}
open RelativeGluing (Map sub_Map)
open Glue36
variable {w v h : Expr}
namespace Transport
open TT.Form TT.Induction Disjunction
def map (x f i j p : Form) := lam (app f i) fun u => carry 0 x f i u j p
def statement (x f i j p : Form) := isEquiv (app f i) (app f j) (map x f i j p)
def rule := all (U 0) fun x => all (arr x (U 0)) fun f =>
  all x fun i => all x fun j => all (eq i j) (statement x f i j)
def term := lam GluingHorn.qi fun q =>
  lam (U 0) fun x => lam (arr x (U 0)) fun f => lam x fun i =>
  lam x fun j => lam (eq i j) fun p =>
    let a := app f i
    let e := lam a id
    let h := lam a refl
    induction 0 x i (lam x fun y => lam (eq i y) (statement x f i y))
      (six q a a e e h h) j p

theorem checked : Every .empty (term 0) (arr GluingHorn.qi rule 0) :=
  validate (by unfold accepts; decide +kernel)
def op := Expr.two .app (term 0) (qinvRule 0).read
theorem ready (Γ : Env) : Judges Γ op (rule 0) :=
  (checked.closed 0 Γ).app (qinv Γ 0)
end Transport

namespace Transport
def along (x f i j p : Expr) := Expr.bind .lam (.two .app f i)
  (Display.carry 0 (x.wk 0) (f.wk 0) (i.wk 0) (.var 0) (j.wk 0) (p.wk 0))
def goal (x f i j p : Expr) :=
  invertible (.two .app f i) (.two .app f j) (along x f i j p)
def atEnd (x f i j : Expr) := Expr.bind .pi (.two .ident i j)
  (goal (x.wk 0) (f.wk 0) (i.wk 0) (j.wk 0) (.var 0))
def atStart (x f i : Expr) := Expr.bind .pi x (atEnd (x.wk 0) (f.wk 0) (i.wk 0) (.var 0))
def atFamily (x f : Expr) := Expr.bind .pi x (atStart (x.wk 0) (f.wk 0) (.var 0))
def domain (x : Expr) := Expr.bind .pi (x.fn (.univ 0)) (atFamily (x.wk 0) (.var 0))
theorem sub_goal (s : Sub) (x f i j p : Expr) :
    sub s (goal x f i j p) = goal (sub s x) (sub s f) (sub s i) (sub s j) (sub s p) := by
  simp only [goal,sub_invertible,along,sub,Display.sub_carry,sub_wk]; rfl
theorem sub_end (s : Sub) (x f i j : Expr) :
    sub s (atEnd x f i j) = atEnd (sub s x) (sub s f) (sub s i) (sub s j) := by
  simp only [atEnd,sub,sub_goal,sub_wk]; rfl
theorem sub_start (s : Sub) (x f i : Expr) :
    sub s (atStart x f i) = atStart (sub s x) (sub s f) (sub s i) := by
  simp only [atStart,sub,sub_end,sub_wk]; rfl
theorem sub_family (s : Sub) (x f : Expr) :
    sub s (atFamily x f) = atFamily (sub s x) (sub s f) := by
  simp only [atFamily,sub,sub_start,sub_wk]; rfl
theorem sub_domain (s : Sub) (x : Expr) : sub s (domain x) = domain (sub s x) := by
  simp only [domain,sub,sub_fn,sub_family,sub_wk]; rfl

theorem apply {f : Expr} (hx : Judges Γ x (.univ 0)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hi : Judges Γ i x) (hj : Judges Γ j x) (hp : Judges Γ p (.two .ident i j)) :
    ∃ k, Judges Γ k (goal x f i j p) := by
  have h : Judges Γ op (.bind .pi (.univ 0) (domain (.var 0))) := ready Γ
  have a := h.app hx
  rw [← sub_replace,sub_domain] at a
  change Judges Γ _ (domain x) at a
  have b := a.app hf
  rw [← sub_replace,sub_family,sub_replace,Expr.sub_wk] at b
  change Judges Γ _ (atFamily x f) at b
  have c := b.app hi
  rw [← sub_replace,sub_start,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk] at c
  change Judges Γ _ (atStart x f i) at c
  have d := c.app hj
  rw [← sub_replace,sub_end,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk,
    sub_replace,Expr.sub_wk] at d
  change Judges Γ _ (atEnd x f i j) at d
  have e := d.app hp
  rw [← sub_replace,sub_goal,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk,
    sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk] at e
  exact ⟨_,e⟩
end Transport

end RSTT.FlatParameters.Derivation.Triangle39
