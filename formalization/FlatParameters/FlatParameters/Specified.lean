import FlatParameters.OverBase
import FlatParameters.FlatDescent
import FlatParameters.TestSpace

/-! The over-base criterion applied to arbitrary terms. -/
namespace RSTT.FlatParameters.Specified
open TT
variable {Γ : Env} {a b c f g k u v e h : Expr} {i : Nat}

def embedding (a c f : Expr) := Expr.bind .pi c
  (Test.prop (fiber (a.wk 0) (f.wk 0) (.var 0)))
def commutes (a f g k : Expr) := Expr.bind .pi a
  (.two .ident (twice (g.wk 0) (k.wk 0) (.var 0)) (Display.eval f))
def outcome (a b c f g k : Expr) := (embedding a c f).fn ((embedding b c g).fn
  ((Descent.all a b c f g).fn ((commutes a f g k).fn (invertible a b k))))
def result (a b c f g : Expr) := Expr.bind .pi (a.fn b)
  (outcome (a.wk 0) (b.wk 0) (c.wk 0) (f.wk 0) (g.wk 0) (.var 0))
def second (a b c f : Expr) := Expr.bind .pi (b.fn c)
  (result (a.wk 0) (b.wk 0) (c.wk 0) (f.wk 0) (.var 0))
def first (a b c : Expr) := Expr.bind .pi (a.fn c)
  (second (a.wk 0) (b.wk 0) (c.wk 0) (.var 0))
def base (i : Nat) (a b : Expr) := Expr.bind .pi (.univ i) (first (a.wk 0) (b.wk 0) (.var 0))
def source (i : Nat) (a : Expr) := Expr.bind .pi (.univ i) (base i (a.wk 0) (.var 0))

theorem sub_embedding (s : Sub) (a c f : Expr) :
    sub s (embedding a c f) = embedding (sub s a) (sub s c) (sub s f) := by
  simp only [embedding,sub,Test.sub_prop,sub_fiber,sub_wk]; rfl

theorem sub_commutes (s : Sub) (a f g k : Expr) :
    sub s (commutes a f g k) = commutes (sub s a) (sub s f) (sub s g) (sub s k) := by
  simp only [commutes,twice,Display.eval,sub,sub_wk]; rfl

theorem sub_outcome (s : Sub) (a b c f g k : Expr) :
    sub s (outcome a b c f g k) =
      outcome (sub s a) (sub s b) (sub s c) (sub s f) (sub s g) (sub s k) := by
  simp only [outcome, sub_fn, sub_embedding, Descent.sub_all, sub_commutes, sub_invertible]

theorem sub_result (s : Sub) (a b c f g : Expr) :
    sub s (result a b c f g) = result (sub s a) (sub s b) (sub s c) (sub s f) (sub s g) := by
  simp only [result, sub, sub_fn, sub_outcome, sub_wk]; rfl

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

def apply (i : Nat) (a b c f g k u v e h : Expr) :=
  let firstSix := evaluate (evaluate (evaluate (Derivation.subProof i) a b) c f) g k
  evaluate (evaluate firstSix u v) e h

theorem applyTyped (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ i))
    (hc : Judges Γ c (.univ i)) (hf : Judges Γ f (a.fn c)) (hg : Judges Γ g (b.fn c))
    (hk : Judges Γ k (a.fn b)) (hu : Judges Γ u (embedding a c f))
    (hv : Judges Γ v (embedding b c g)) (he : Judges Γ e (Descent.all a b c f g))
    (hh : Judges Γ h (commutes a f g k)) :
    Judges Γ (apply i a b c f g k u v e h) (invertible a b k) := by
  have t : Judges Γ (Derivation.subProof i)
      (.bind .pi (.univ i) (source i (.var 0))) := Derivation.subProofTyped Γ i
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
  have u5 := u4.app hk
  rw [← sub_replace, sub_outcome] at u5
  simp only [sub_replace, Expr.sub_wk] at u5
  change Judges Γ _ (outcome a b c f g k) at u5
  exact (((u5.applyFn hu).applyFn hv).applyFn he).applyFn hh

end RSTT.FlatParameters.Specified
