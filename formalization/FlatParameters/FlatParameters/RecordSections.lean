import FlatParameters.FlatPairs

/-! Distribute sections over a binary record and pass to flat types.
The first field may be smaller than the second. -/
namespace RSTT.FlatParameters.Products
open TT LICS.Mode
variable {Γ : Env} {x y p q h : Expr} {i j : Nat}

def record (y p q : Expr) :=
  Expr.bind .lam y (pairOf (Display.eval p) (Display.eval q))

theorem evalCongr {p' q' : Expr} (e : Conv p p') (r : Conv q q') :
    Conv (pairOf (Display.eval p) (Display.eval q)) (pairOf (Display.eval p') (Display.eval q')) :=
  pairCongr (.two (convWk e) (.refl _)) (.two (convWk r) (.refl _))

theorem recordBeta (y p q t : Expr) :
    Conv (.two .app (record y p q) t) (pairOf (.two .app p t) (.two .app q t)) := by
  apply Conv.trans .beta
  rw [← sub_replace,sub_pairOf,sub_replace,Display.evalBeta,sub_replace,Display.evalBeta]
  exact .refl _

theorem sub_record (s : Sub) (y p q : Expr) :
    sub s (record y p q) = record (sub s y) (sub s p) (sub s q) := by
  simp only [record,Display.eval,sub,sub_pairOf,sub_wk]; rfl

theorem wk_record (y p q : Expr) :
    (record y p q).wk 0 = record (y.wk 0) (p.wk 0) (q.wk 0) := by
  simp only [wk_subst,sub_record]

theorem sectionBeta (x p h : Expr) :
    Conv (Display.eval (after x p h)) (Display.sectionBody p h) := by
  rw [Display.eval,wk_after]
  exact afterBeta _ _ _ _

theorem splitBeta (x y p q h : Expr) :
    Conv (together x (after x p h) (after x q h))
      (Display.sections x (record y p q) h) := by
  apply Conv.bind (.refl _)
  rw [Display.sectionBody,wk_record]
  exact .trans (pairCongr (sectionBeta _ _ _) (sectionBeta _ _ _)) (recordBeta _ _ _ _).symm

def divided (i j : Nat) (x p q h : Expr) := divide i j x (after x p h) (after x q h)

def separate (i j : Nat) (x y p q h : Expr) :=
  let a := Display.sections x p h
  let b := Display.sections x q h
  let c := Display.sections x (record y p q) h
  Equiv.compose i i (.one .flat c) (.one .flat (pairOf a b))
    (pairOf (.one .flat a) (.one .flat b))
    (FlatEquiv.map i i c (pairOf a b) (divided i j x p q h)) (splitFlat i a b)

theorem level (le : i = j ∨ i = j + 1) : max i j = i :=
  Nat.max_eq_left (by omega)

theorem recordTyped (le : i = j ∨ i = j+1)
    (hy : Judges Γ y (.univ i)) (hp : Judges Γ p (y.fn (.univ j)))
    (hq : Judges Γ q (y.fn (.univ i))) :
    Judges Γ (record y p q) (y.fn (.univ i)) := by
  have t := pairTyped (Display.evalTyped hp) (Display.evalTyped hq)
  rw [Nat.max_comm,level le] at t
  exact .lam hy t

theorem sectionsTyped (le : i = j ∨ i = j+1)
    (hx : Judges Γ x (.univ i)) (hp : Judges Γ p (y.fn (.univ j))) (hh : Judges Γ h (x.fn y)) :
    Judges Γ (Display.sections x p h) (.univ i) := by
  have t := Display.sectionsTyped hx hp hh
  rw [level le] at t
  exact t

theorem dividedTyped (le : i = j ∨ i = j+1)
    (hx : Judges Γ x (.univ i)) (hy : Judges Γ y (.univ i))
    (hp : Judges Γ p (y.fn (.univ j))) (hq : Judges Γ q (y.fn (.univ i)))
    (hh : Judges Γ h (x.fn y)) :
    Judges Γ (divided i j x p q h) (equivType (Display.sections x (record y p q) h)
      (pairOf (Display.sections x p h) (Display.sections x q h))) := by
  have t := divideTyped le hx (hx.after hp hh) (hx.after hq hh)
  have a := sectionsTyped le hx hp hh
  have b := sectionsTyped (.inl rfl) hx hq hh
  have c := sectionsTyped (.inl rfl) hx (recordTyped le hy hp hq) hh
  exact t.conv (equivTyped c (sameTyped a b)) (equivCongr (splitBeta _ _ _ _ _)
    (pairCongr (.bind (.refl _) (sectionBeta _ _ _)) (.bind (.refl _) (sectionBeta _ _ _))))

theorem separateTyped (le : i = j ∨ i = j+1)
    (hx : Judges (Γ.lock flat) x (.univ i)) (hy : Judges (Γ.lock flat) y (.univ i))
    (hp : Judges (Γ.lock flat) p (y.fn (.univ j))) (hq : Judges (Γ.lock flat) q (y.fn (.univ i)))
    (hh : Judges (Γ.lock flat) h (x.fn y)) :
    Judges Γ (separate i j x y p q h) (equivType (.one .flat (Display.sections x (record y p q) h))
      (pairOf (.one .flat (Display.sections x p h)) (.one .flat (Display.sections x q h)))) := by
  have a := sectionsTyped le hx hp hh
  have b := sectionsTyped (.inl rfl) hx hq hh
  have c := sectionsTyped (.inl rfl) hx (recordTyped le hy hp hq) hh
  exact Equiv.composeTyped (.flat c) (.flat (sameTyped a b)) (sameTyped (.flat a) (.flat b))
    (FlatEquiv.mapTyped c (sameTyped a b) (dividedTyped le hx hy hp hq hh)) (splitFlatTyped a b)

end RSTT.FlatParameters.Products
