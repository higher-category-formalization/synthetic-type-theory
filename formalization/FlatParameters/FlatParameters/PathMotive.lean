import FlatParameters.FlatFiberHomotopy

/-! Path induction with the body of the motive under two binders.
Applying the motive reduces to simultaneous substitution. -/
namespace RSTT.FlatParameters
open TT
variable {Γ : Env} {a b x y z p t : Expr} {i j : Nat}

def feed (y p : Expr) := sub (replaceAt 0 p) ∘ lift (replaceAt 0 y)
abbrev shift2 (a : Expr) := (a.wk 0).wk 0

theorem feed0 (y p : Expr) : feed y p 0 = p := rfl
theorem feed1 (y p : Expr) : feed y p 1 = y := by
  change sub (replaceAt 0 p) (y.wk 0) = _
  rw [sub_replace, Expr.sub_wk]

theorem feed2 (y p a : Expr) : sub (feed y p) (shift2 a) = a := by
  rw [feed, ← sub_sub, shift2, sub_wk, sub_replace, Expr.sub_wk, sub_replace, Expr.sub_wk]

def pathMotive (a x b : Expr) := Expr.bind .lam a (.bind .lam (identAt x) b)
def pathRec (j : Nat) (a x b d y p : Expr) :=
  evaluate (evaluate (.two (.ind j) a x) (pathMotive a x b) d) y p

theorem pathMotiveBeta (a x b y p : Expr) :
    Conv (evaluate (pathMotive a x b) y p) (sub (feed y p) b) := by
  apply Conv.trans (.two .beta (.refl _))
  rw [← sub_replace, sub]
  apply Conv.trans .beta
  rw [← sub_replace, sub_sub]
  exact .refl _

theorem pathMotiveTyped (ha : Judges Γ a (.univ i)) (hx : Judges Γ x a)
    (hb : Judges ((Γ.bind a).bind (identAt x)) b (.univ j)) :
    Judges Γ (pathMotive a x b) (motive j a x) :=
  .lam ha (.lam (.ident (ha.wk a) (hx.wk a) .here) hb)

theorem feedTyped (hb : Judges ((Γ.bind a).bind (identAt x)) b (.univ j))
    (hy : Judges Γ y a) (hp : Judges Γ p (.two .ident x y)) :
    Judges Γ (sub (feed y p) b) (.univ j) := by
  have h := hb.replace (SubOK.under (SubOK.single (μ:=.plain) hy) (μ:=.plain))
  rw [identAt, sub_replace, Expr.subst, Expr.sub_wk] at h
  rw [feed, ← sub_sub]
  exact h.replace (SubOK.single (μ:=.plain) hp)

theorem pathRecTyped (ha : Judges Γ a (.univ i)) (hx : Judges Γ x a)
    (hb : Judges ((Γ.bind a).bind (identAt x)) b (.univ j))
    (hd : Judges Γ t (sub (feed x (.one .refl x)) b))
    (hy : Judges Γ y a) (hp : Judges Γ p (.two .ident x y)) :
    Judges Γ (pathRec j a x b t y p) (sub (feed y p) b) := by
  have m := pathMotiveTyped ha hx hb
  have h := hd.conv (m.evaluateMotive hx (.refl hx)) (pathMotiveBeta _ _ _ _ _).symm
  exact (Judges.j ha hx m h hy hp).conv (feedTyped hb hy hp) (pathMotiveBeta _ _ _ _ _)

theorem pathRecBeta (j : Nat) (a x b d : Expr) :
    Conv (pathRec j a x b d x (.one .refl x)) d := .ind

def along (Γ : Env) (a x : Expr) := (Γ.bind a).bind (identAt x)
theorem alongPoint (Γ : Env) (a x : Expr) :
    Judges (along Γ a x) (.var 1) (shift2 a) :=
  (Judges.here (a:=a)).wk _
theorem alongPath (Γ : Env) (a x : Expr) :
    Judges (along Γ a x) (.var 0) (.two .ident (shift2 x) (.var 1)) :=
  Judges.here (a:=identAt x)
theorem alongLift (h : Judges Γ t b) (a x : Expr) :
    Judges (along Γ a x) (shift2 t) (shift2 b) :=
  (h.wk a).wk _
theorem alongFn (h : Judges Γ t (a.fn b)) (y x : Expr) :
    Judges (along Γ y x) (shift2 t) ((shift2 a).fn (shift2 b)) :=
  (h.wkFn y).wkFn _

end RSTT.FlatParameters
