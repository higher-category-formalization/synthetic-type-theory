import FlatParameters.QuasiInverse

/-! Equivalences with independent source and target levels. -/
namespace RSTT.FlatParameters
open TT
variable {Γ : Env} {a b f p x y : Expr} {i j : Nat}

theorem sub_invertible (s : Sub) (a b f : Expr) :
    sub s (invertible a b f) = invertible (sub s a) (sub s b) (sub s f) := by
  simp only [invertible, sub, sub_contraction, sub_fiber, sub_wk]; rfl

theorem wk_invertible (a b f : Expr) :
    (invertible a b f).wk 0 = invertible (a.wk 0) (b.wk 0) (f.wk 0) := by
  simp only [wk_subst, sub_invertible]

theorem wk_equivType (a b : Expr) :
    (equivType a b).wk 0 = equivType (a.wk 0) (b.wk 0) := by
  simp only [wk_subst, sub_equivType]

theorem wkInvertible (h : Judges Γ p (invertible a b f)) (t : Expr) :
    Judges (Γ.bind t) (p.wk 0) (invertible (a.wk 0) (b.wk 0) (f.wk 0)) := by
  rw [← wk_invertible]
  exact h.wk t

theorem wkEquiv (h : Judges Γ p (equivType a b)) (t : Expr) :
    Judges (Γ.bind t) (p.wk 0) (equivType (a.wk 0) (b.wk 0)) := by
  rw [← wk_equivType]
  exact h.wk t

theorem equivTyped (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j)) :
    Judges Γ (equivType a b) (.univ (max i j)) := by
  have v : Judges (Γ.bind (a.fn b)) (.var 0) ((a.wk 0).fn (b.wk 0)) := by
    rw [← wk_fn]; exact .here
  have h := Judges.sigma (ha.fn hb) (invertibleTyped (ha.wk _) (hb.wk _) v)
  rw [Nat.max_eq_right (Nat.le_max_right i j), Nat.max_self] at h
  exact h

theorem equivBody (a b f : Expr) :
    Expr.subst 0 f (invertible (a.wk 0) (b.wk 0) (.var 0)) = invertible a b f := by
  rw [← sub_replace, sub_invertible, sub_replace, Expr.sub_wk, sub_replace, Expr.sub_wk]; rfl

theorem packEquiv (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j))
    (hf : Judges Γ f (a.fn b)) (hp : Judges Γ p (invertible a b f)) :
    Judges Γ (.pack (equivType a b) f p) (equivType a b) := by
  refine .pack (equivTyped ha hb) hf ?_
  rw [equivBody]; exact hp

theorem equivProof (h : Judges Γ p (equivType a b)) :
    Judges Γ (.one .snd p) (invertible a b (.one .fst p)) := by
  have u := Judges.snd h
  rw [equivBody] at u; exact u

theorem inverseBeta (r p y : Expr) :
    Conv (.two .app (backwards r p) y) (inverseTerm p y) := by
  apply Conv.trans .beta
  simp only [inverseTerm, chosen, Expr.subst, Expr.sub_wk]; exact .refl _

theorem inverseLeft (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j))
    (hf : Judges Γ f (a.fn b)) (hp : Judges Γ p (invertible a b f)) (hx : Judges Γ x a) :
    Judges Γ (leftPath a f p x) (roundTrip (backwards b p) f x) :=
  (leftLawTyped ha hb hf hp hx).conv
    (roundTripTyped ha (inverseMap hb hp) hf hx) (.two (inverseBeta _ _ _).symm (.refl _))

theorem inverseRight (hb : Judges Γ b (.univ j))
    (hf : Judges Γ f (a.fn b)) (hp : Judges Γ p (invertible a b f)) (hy : Judges Γ y b) :
    Judges Γ (counitPath p y) (roundTrip f (backwards b p) y) :=
  (rightLaw hp hy).conv (roundTripTyped hb hf (inverseMap hb hp) hy)
    (.two (.two (.refl _) (inverseBeta _ _ _).symm) (.refl _))

theorem wk_backwards (b p : Expr) :
    (backwards b p).wk 0 = backwards (b.wk 0) (p.wk 0) := by
  rw [wk_subst, wk_subst, wk_subst]
  simp only [backwards, inverseTerm, chosen, sub, sub_wk]; rfl

end RSTT.FlatParameters
