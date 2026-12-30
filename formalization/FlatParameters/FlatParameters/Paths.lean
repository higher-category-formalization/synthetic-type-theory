import FlatParameters.Action
import FlatParameters.Based

/-! Unary motives for transport, path reversal and concatenation.
The second path is eliminated in the concatenation. -/
namespace RSTT.FlatParameters
open TT LICS.Mode
variable {Γ : Env} {a b x y z p q d : Expr} {i j : Nat}

def unaryMotive (a x b : Expr) :=
  Expr.bind .lam a (.bind .lam (identAt x) (b.wk 0))

def transport (j : Nat) (a x b d y p : Expr) :=
  evaluate (evaluate (.two (.ind j) a x) (unaryMotive a x b) d) y p

def reverse (i : Nat) (a x y p : Expr) :=
  transport i a x (.two .ident (.var 0) (x.wk 0)) (.one .refl x) y p

def concat (i : Nat) (a x y z p q : Expr) :=
  transport i a y (identAt x) p z q

theorem ignorePath (a b c y p : Expr) :
    Conv (evaluate (.bind .lam a (.bind .lam b (c.wk 0))) y p) (Expr.subst 0 y c) := by
  apply Conv.trans (.two .beta (.refl _))
  rw [← sub_replace, sub, sub_wk]
  apply Conv.trans .beta
  rw [Expr.sub_wk, sub_replace]
  exact .refl _

theorem Judges.unary (ha : Judges Γ a (.univ i)) (hx : Judges Γ x a)
    (hb : Judges (Γ.bind a) b (.univ j)) :
    Judges Γ (unaryMotive a x b) (motive j a x) :=
  .lam ha (.lam (.ident (ha.wk a) (hx.wk a) .here) (hb.wk _))

theorem Judges.evaluateMotive {m : Expr} (hm : Judges Γ m (motive j a x))
    (hy : Judges Γ y a) (hp : Judges Γ p (.two .ident x y)) :
    Judges Γ (evaluate m y p) (.univ j) := by
  have k := hm.app hy
  rw [← sub_replace, sub_fn, sub_replace, identAt, Expr.subst, Expr.sub_wk] at k
  exact k.applyFn hp

theorem Judges.transport (ha : Judges Γ a (.univ i)) (hx : Judges Γ x a)
    (hb : Judges (Γ.bind a) b (.univ j)) (hd : Judges Γ d (Expr.subst 0 x b))
    (hy : Judges Γ y a) (hp : Judges Γ p (.two .ident x y)) :
    Judges Γ (transport j a x b d y p) (Expr.subst 0 y b) := by
  have m := Judges.unary ha hx hb
  have r := hd.conv (m.evaluateMotive hx (.refl hx)) (ignorePath _ _ _ _ _).symm
  exact (Judges.j ha hx m r hy hp).conv (hb.inst hy) (ignorePath _ _ _ _ _)

theorem Judges.reverse (ha : Judges Γ a (.univ i)) (hx : Judges Γ x a)
    (hy : Judges Γ y a) (hp : Judges Γ p (.two .ident x y)) :
    Judges Γ (reverse i a x y p) (.two .ident y x) := by
  have b := Judges.ident (ha.wk a) Judges.here (hx.wk a)
  have v := Judges.transport ha hx b (d:=.one .refl x) ?_ hy hp
  · rw [Expr.subst, Expr.sub_wk] at v; exact v
  · rw [Expr.subst, Expr.sub_wk]; exact .refl hx

theorem Judges.concat (ha : Judges Γ a (.univ i)) (hx : Judges Γ x a)
    (hy : Judges Γ y a) (hz : Judges Γ z a)
    (hp : Judges Γ p (.two .ident x y)) (hq : Judges Γ q (.two .ident y z)) :
    Judges Γ (concat i a x y z p q) (.two .ident x z) := by
  have b := Judges.ident (ha.wk a) (hx.wk a) Judges.here
  have v := Judges.transport ha hy b (d:=p) ?_ hz hq
  · rw [Expr.subst, Expr.sub_wk] at v; exact v
  · rw [Expr.subst, Expr.sub_wk]; exact hp

theorem transportRefl (j : Nat) (a x b d : Expr) :
    Conv (transport j a x b d x (.one .refl x)) d := .ind

theorem reverseRefl (i : Nat) (a x : Expr) :
    Conv (reverse i a x x (.one .refl x)) (.one .refl x) := .ind

theorem concatRefl (i : Nat) (a x y p : Expr) :
    Conv (concat i a x y y p (.one .refl y)) p := .ind

theorem transport_sub (s : Sub) (j : Nat) (a x b d y p : Expr) :
    sub s (transport j a x b d y p) =
      transport j (sub s a) (sub s x) (sub (lift s) b) (sub s d) (sub s y) (sub s p) := by
  simp only [transport, unaryMotive, identAt, evaluate, sub, sub_wk]
  rfl

theorem reverse_sub (s : Sub) (i : Nat) (a x y p : Expr) :
    sub s (reverse i a x y p) = reverse i (sub s a) (sub s x) (sub s y) (sub s p) := by
  simp only [reverse, transport_sub, sub, sub_wk]
  rfl

theorem concat_sub (s : Sub) (i : Nat) (a x y z p q : Expr) :
    sub s (concat i a x y z p q) =
      concat i (sub s a) (sub s x) (sub s y) (sub s z) (sub s p) (sub s q) := by
  simp only [concat, identAt, transport_sub, sub, sub_wk]
  rfl

end RSTT.FlatParameters
