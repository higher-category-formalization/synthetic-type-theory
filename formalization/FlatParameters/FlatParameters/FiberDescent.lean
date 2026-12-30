import FlatParameters.ByFibers

/-! The fiberwise criterion in arbitrary contexts. -/
namespace RSTT.FlatParameters.Descent
open TT
variable {Γ : Env} {a b c f g h : Expr} {i : Nat}

def point (a b f g z : Expr) := equivType (fiber a f z) (fiber b g z)
def all (a b c f g : Expr) := Expr.bind .pi c
  (point (a.wk 0) (b.wk 0) (f.wk 0) (g.wk 0) (.var 0))
def result (a b c f g : Expr) := (all a b c f g).fn (equivType a b)
def second (a b c f : Expr) := Expr.bind .pi (b.fn c)
  (result (a.wk 0) (b.wk 0) (c.wk 0) (f.wk 0) (.var 0))
def first (a b c : Expr) := Expr.bind .pi (a.fn c)
  (second (a.wk 0) (b.wk 0) (c.wk 0) (.var 0))
def base (i : Nat) (a b : Expr) := Expr.bind .pi (.univ i) (first (a.wk 0) (b.wk 0) (.var 0))
def source (i : Nat) (a : Expr) := Expr.bind .pi (.univ i) (base i (a.wk 0) (.var 0))

theorem sub_point (s : Sub) (a b f g z : Expr) :
    sub s (point a b f g z) = point (sub s a) (sub s b) (sub s f) (sub s g) (sub s z) := by
  simp only [point, sub_equivType, sub_fiber]

theorem sub_all (s : Sub) (a b c f g : Expr) :
    sub s (all a b c f g) = all (sub s a) (sub s b) (sub s c) (sub s f) (sub s g) := by
  simp only [all, sub, sub_point, sub_wk]; rfl

theorem sub_result (s : Sub) (a b c f g : Expr) :
    sub s (result a b c f g) = result (sub s a) (sub s b) (sub s c) (sub s f) (sub s g) := by
  simp only [result, sub_fn, sub_all, sub_equivType]

theorem sub_second (s : Sub) (a b c f : Expr) :
    sub s (second a b c f) = second (sub s a) (sub s b) (sub s c) (sub s f) := by
  simp only [second, sub, sub_fn, sub_result, sub_wk]; rfl

theorem sub_first (s : Sub) (a b c : Expr) :
    sub s (first a b c) = first (sub s a) (sub s b) (sub s c) := by
  simp only [first, sub, sub_fn, sub_second, sub_wk]; rfl

theorem sub_base (s : Sub) (i : Nat) (a b : Expr) :
    sub s (base i a b) = base i (sub s a) (sub s b) := by
  simp only [base, sub, sub_first, sub_wk]; rfl

theorem sub_source (s : Sub) (i : Nat) (a : Expr) :
    sub s (source i a) = source i (sub s a) := by
  simp only [source, sub, sub_base, sub_wk]; rfl

def apply (i : Nat) (a b c f g h : Expr) :=
  evaluate (evaluate (evaluate (Derivation.byFibersProof i) a b) c f) g h

theorem applyTyped (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ i))
    (hc : Judges Γ c (.univ i)) (hf : Judges Γ f (a.fn c)) (hg : Judges Γ g (b.fn c))
    (hh : Judges Γ h (all a b c f g)) : Judges Γ (apply i a b c f g h) (equivType a b) := by
  have t : Judges Γ (Derivation.byFibersProof i)
      (.bind .pi (.univ i) (source i (.var 0))) := Derivation.byFibersAt Γ i
  have u0 := t.app ha
  rw [← sub_replace, sub_source] at u0
  change Judges Γ _ (source i a) at u0
  have u1 := u0.app hb
  rw [← sub_replace, sub_base] at u1
  simp only [sub_replace, Expr.sub_wk] at u1
  change Judges Γ _ (base i a b) at u1
  have u2 := u1.app hc
  rw [← sub_replace, sub_first] at u2
  simp only [sub_replace, Expr.sub_wk] at u2
  change Judges Γ _ (first a b c) at u2
  have u3 := u2.app hf
  rw [← sub_replace, sub_second] at u3
  simp only [sub_replace, Expr.sub_wk] at u3
  change Judges Γ _ (second a b c f) at u3
  have u4 := u3.app hg
  rw [← sub_replace, sub_result] at u4
  simp only [sub_replace, Expr.sub_wk] at u4
  change Judges Γ _ (result a b c f g) at u4
  exact u4.applyFn hh

end RSTT.FlatParameters.Descent
