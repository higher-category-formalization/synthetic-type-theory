import FlatParameters.CanonicalNames

/-! Stability of the specified map, including the covariance data. -/
namespace RSTT.FlatParameters
open TT

theorem fixedSub (s : Sub) (t : Expr) (k : Nat) (h : Expr.inScope k t)
    (d : ∀ i, i < k → s i = .var i) : sub s t = t := by
  induction t generalizing k s <;> simp only [Expr.inScope, Bool.and_eq_true, decide_eq_true_eq] at h
  case var => exact d _ h
  case bind ih ih' =>
    rw [sub, ih _ _ h.1 d, ih' _ _ h.2]
    intro i l
    cases i with
    | zero => rfl
    | succ m => rw [lift,d m (Nat.lt_of_succ_lt_succ l)]; rfl
  case one ih => rw [sub,ih _ _ h d]
  case two ih ih' => rw [sub,ih _ _ h.1 d,ih' _ _ h.2 d]
  case pack i j l => rw [sub,i _ _ h.1.1 d,j _ _ h.1.2 d,l _ _ h.2 d]
  all_goals rfl

theorem constSub (s : Sub) {t a : Expr} (h : Judges .empty t a) : sub s t = t :=
  fixedSub _ _ 0 h.scope (fun _ e => False.elim (Nat.not_lt_zero _ e))

namespace Space
theorem sub_restrict (s : Sub) (x f u : Expr) :
    sub s (restrict x f u) = restrict (sub s x) (sub s f) (sub s u) := by
  simp only [restrict,Expr.power,sub,sub_fn,sub_after,sub_wk]; rfl

theorem sub_families (s : Sub) (x : Expr) :
    sub s (families x) = families (sub s x) := by
  simp only [families, base, universe₀, Display.sub_total, sub_property, sub_fn, sub]

theorem sub_pulled (s : Sub) (x f : Expr) :
    sub s (pulled x f) = pulled (sub s x) (sub s f) := by
  simp only [pulled,sub,sub_families,sub_after,sub_restrict,
    constSub s (decoder .empty)]; rfl

theorem sub_assign (s : Sub) (x : Expr) :
    sub s (assign x) = assign (sub s x) := by
  simp only [assign,maps,sub,sub_fn,sub_pulled,sub_wk]; rfl

theorem wk_assign (x : Expr) : (assign x).wk 0 = assign (x.wk 0) := by
  simp only [wk_subst,sub_assign]

end Space
end RSTT.FlatParameters
