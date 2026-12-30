import FlatParameters.ProductEquivalence
import FlatParameters.DisplayPower

/-! Binary products and section splitting in open terms. -/
namespace RSTT.FlatParameters.Products
open TT
variable {Γ : Env} {a b c d e f p q x h : Expr} {i j : Nat}

def pairOf (a b : Expr) := Expr.bind .sigma a (b.wk 0)
def together (x p q : Expr) := Expr.bind .pi x (pairOf (Display.eval p) (Display.eval q))
def splitType (x p q : Expr) :=
  equivType (together x p q) (pairOf (Ext.pi x p) (Ext.pi x q))
def splitAfter (i : Nat) (x p : Expr) := Expr.bind .pi (x.fn (.univ i))
  (splitType (x.wk 0) (p.wk 0) (.var 0))
def splitAt (i j : Nat) (x : Expr) := Expr.bind .pi (x.fn (.univ j))
  (splitAfter i (x.wk 0) (.var 0))

def pairEquivs (a b c d : Expr) :=
  (equivType a c).fn ((equivType b d).fn (equivType (pairOf a b) (pairOf c d)))
def third (i : Nat) (a b c : Expr) :=
  Expr.bind .pi (.univ i) (pairEquivs (a.wk 0) (b.wk 0) (c.wk 0) (.var 0))
def second (i : Nat) (a b : Expr) :=
  Expr.bind .pi (.univ i) (third i (a.wk 0) (b.wk 0) (.var 0))
def first (i : Nat) (a : Expr) := Expr.bind .pi (.univ i) (second i (a.wk 0) (.var 0))

theorem sub_pairOf (s : Sub) (a b : Expr) :
    sub s (pairOf a b) = pairOf (sub s a) (sub s b) := by
  simp only [pairOf, sub, sub_wk]

theorem sub_together (s : Sub) (x p q : Expr) :
    sub s (together x p q) = together (sub s x) (sub s p) (sub s q) := by
  simp only [together, Display.eval, sub, sub_pairOf, sub_wk]; rfl

theorem sub_splitType (s : Sub) (x p q : Expr) :
    sub s (splitType x p q) = splitType (sub s x) (sub s p) (sub s q) := by
  simp only [splitType, sub_equivType, sub_together, sub_pairOf, Ext.sub_pi]

theorem sub_splitAfter (s : Sub) (i : Nat) (x p : Expr) :
    sub s (splitAfter i x p) = splitAfter i (sub s x) (sub s p) := by
  simp only [splitAfter, sub, sub_fn, sub_splitType, sub_wk]; rfl

theorem sub_splitAt (s : Sub) (i j : Nat) (x : Expr) :
    sub s (splitAt i j x) = splitAt i j (sub s x) := by
  simp only [splitAt, sub, sub_fn, sub_splitAfter, sub_wk]; rfl

theorem sub_pairEquivs (s : Sub) (a b c d : Expr) :
    sub s (pairEquivs a b c d) = pairEquivs (sub s a) (sub s b) (sub s c) (sub s d) := by
  simp only [pairEquivs, sub_fn, sub_equivType, sub_pairOf]

theorem sub_third (s : Sub) (i : Nat) (a b c : Expr) :
    sub s (third i a b c) = third i (sub s a) (sub s b) (sub s c) := by
  simp only [third, sub, sub_pairEquivs, sub_wk]; rfl

theorem sub_second (s : Sub) (i : Nat) (a b : Expr) :
    sub s (second i a b) = second i (sub s a) (sub s b) := by
  simp only [second, sub, sub_third, sub_wk]; rfl

theorem sub_first (s : Sub) (i : Nat) (a : Expr) :
    sub s (first i a) = first i (sub s a) := by
  simp only [first, sub, sub_second, sub_wk]; rfl

theorem pairTyped (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j)) :
    Judges Γ (pairOf a b) (.univ (max i j)) := .sigma ha (hb.wk _)

theorem pairCongr (l : Conv a b) (r : Conv c d) :
    Conv (pairOf a c) (pairOf b d) := .bind l (convWk r)

def divide (i j : Nat) (x p q : Expr) :=
  evaluate (.two .app (Derivation.divideProof i j) x) p q

theorem divideTyped (le : i = j ∨ i = j+1)
    (hx : Judges Γ x (.univ i)) (hp : Judges Γ p (x.fn (.univ j)))
    (hq : Judges Γ q (x.fn (.univ i))) :
    Judges Γ (divide i j x p q) (splitType x p q) := by
  have t : Judges Γ (Derivation.divideProof i j)
      (.bind .pi (.univ i) (splitAt i j (.var 0))) := Derivation.divideAt Γ le
  have k := t.app hx
  rw [← sub_replace,sub_splitAt] at k
  change Judges Γ _ (splitAt i j x) at k
  have v := k.app hp
  rw [← sub_replace,sub_splitAfter,sub_replace,Expr.sub_wk] at v
  change Judges Γ _ (splitAfter i x p) at v
  have w := v.app hq
  rw [← sub_replace,sub_splitType] at w
  simp only [sub_replace,Expr.sub_wk] at w
  exact w

def product (i : Nat) (a b c d e f : Expr) :=
  evaluate (evaluate (evaluate (Derivation.productProof i) a b) c d) e f

theorem productTyped (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ i))
    (hc : Judges Γ c (.univ i)) (hd : Judges Γ d (.univ i))
    (he : Judges Γ e (equivType a c)) (hf : Judges Γ f (equivType b d)) :
    Judges Γ (product i a b c d e f) (equivType (pairOf a b) (pairOf c d)) := by
  have t : Judges Γ (Derivation.productProof i)
      (.bind .pi (.univ i) (first i (.var 0))) := Derivation.productAt Γ i
  have u0 := t.app ha
  rw [← sub_replace, sub_first] at u0
  change Judges Γ _ (first i a) at u0
  have u1 := u0.app hb
  rw [← sub_replace, sub_second] at u1
  simp only [sub_replace, Expr.sub_wk] at u1
  change Judges Γ _ (second i a b) at u1
  have u2 := u1.app hc
  rw [← sub_replace, sub_third] at u2
  simp only [sub_replace, Expr.sub_wk] at u2
  change Judges Γ _ (third i a b c) at u2
  have u3 := u2.app hd
  rw [← sub_replace, sub_pairEquivs] at u3
  simp only [sub_replace, Expr.sub_wk] at u3
  change Judges Γ _ (pairEquivs a b c d) at u3
  exact (u3.applyFn he).applyFn hf

end RSTT.FlatParameters.Products
