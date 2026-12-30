import FlatParameters.Display

/-! At reflexivity split the displayed pair, then use path induction
and propositional Ση for the entire fiber. -/
namespace RSTT.FlatParameters.Display
open TT
variable {Γ : Env} {a p x y z u q : Expr} {i j : Nat}

def baseType (a p z : Expr) := Expr.two .ident
  (embed a p (point a p z) (.one .snd z)) (canonical (total a p) (fst a p) z)

def baseMotive (a p : Expr) := Expr.bind .lam (total a p) (baseType (a.wk 0) (p.wk 0) (.var 0))
def baseCase (a p : Expr) :=
  Expr.bind .lam a (.bind .lam (eval p)
    (.one .refl (embed (shift2 a) (shift2 p) (.var 1) (.var 0))))
def base (a p z : Expr) := Expr.two .split z (baseCase a p)

def moveType (j : Nat) (a p z y q : Expr) :=
  Expr.two .ident (embed a p y (carry j a p (point a p z) (.one .snd z) y q))
    (.pack (over a p y) z q)
def moveMotive (j : Nat) (a p z : Expr) :=
  moveType j (shift2 a) (shift2 p) (shift2 z) (.var 1) (.var 0)
def move (i j : Nat) (a p z y q : Expr) :=
  pathRec (max i j) a (point a p z) (moveMotive j a p z) (base a p z) y q

def embedGet (i j : Nat) (a p y z : Expr) :=
  let w := over a p y
  let g := get j a p y z
  let e := move i j a p (.one .fst z) y (.one .snd z)
  let r := repackPath (total a p) (FlatFiber.fiberBody (fst a p) y) z
  concat (max i j) w (embed a p y g) (repack w z) z e r

theorem sub_baseType (s : Sub) (a p z : Expr) :
    sub s (baseType a p z) = baseType (sub s a) (sub s p) (sub s z) := by
  simp only [baseType, point, sub_embed, sub_total, sub_fst, Image.sub_canonical, sub]

theorem sub_baseMotive (s : Sub) (a p : Expr) :
    sub s (baseMotive a p) = baseMotive (sub s a) (sub s p) := by
  simp only [baseMotive, sub_baseType, sub_total, sub, sub_wk]; rfl

theorem wk_baseMotive (a p : Expr) :
    (baseMotive a p).wk 0 = baseMotive (a.wk 0) (p.wk 0) := by simp only [wk_subst, sub_baseMotive]

theorem baseBeta (a p z : Expr) :
    Conv (.two .app (baseMotive a p) z) (baseType a p z) := by
  apply Conv.trans .beta
  rw [← sub_replace, sub_baseType]
  simp only [sub_replace, Expr.sub_wk]; exact .refl _

theorem basePairBeta (a p x u : Expr) :
    Conv (.two .app (baseMotive a p) (.pack (total a p) x u))
      (.two .ident (embed a p x u) (embed a p x u)) := by
  have t := pointBeta a p x u
  exact .trans (baseBeta _ _ _)
    (.two (embedCongr a p t .snd) (.pack (overCongr a p t) (.refl _) (.one t)))

theorem feedMove (j : Nat) (a p z y q : Expr) :
    sub (feed y q) (moveMotive j a p z) = moveType j a p z y q := by
  simp only [moveMotive, moveType, point, sub_embed, sub_carry, sub_over, sub_fst,
    sub, feed0, feed1, feed2]

section
variable (ha : Judges Γ a (.univ i)) (hp : Judges Γ p (a.fn (.univ j)))
include ha hp

theorem baseTypeTyped (hz : Judges Γ z (total a p)) :
    Judges Γ (baseType a p z) (.univ (max i j)) := by
  have f := fstTyped ha hp
  have t := f.applyFn hz
  exact .ident (overTyped ha hp t) (embedTyped ha hp t (secondAt ha hp hz))
    (Image.canonicalTyped (totalTyped ha hp) ha f hz)

theorem baseMotiveTyped :
    Judges Γ (baseMotive a p) ((total a p).fn (.univ (max i j))) := by
  let t := total a p
  have k := Judges.here (Γ:=Γ) (a:=total a p)
  rw [wk_total] at k
  exact .lam (totalTyped ha hp) (baseTypeTyped (ha.wk t) (hp.wkFn t) k)

theorem baseCaseTyped :
    Judges Γ (baseCase a p) (splitType a (eval p) (baseMotive a p)) := by
  let d := eval p
  have x := (Judges.here (Γ:=Γ) (a:=a)).wk d
  have u := Judges.here (Γ:=Γ.bind a) (a:=d)
  have h := (ha.wk a).wk d
  have r := (hp.wkFn a).wkFn d
  have t := ((baseMotiveTyped ha hp).wkFn a).wkFn d
  rw [wk_total, wk_total, wk_baseMotive, wk_baseMotive] at t
  have m := t.applyFn (pairTyped h r x u)
  have v := (Judges.refl (embedTyped h r x u)).conv m (basePairBeta _ _ _ _).symm
  rw [splitType, wk_baseMotive, wk_baseMotive]
  change Judges Γ _ (.bind .pi a (.bind .pi (eval p) (.two .app (baseMotive (shift2 a) (shift2 p))
    (.pack (shift2 (total a p)) (.var 1) (.var 0)))))
  unfold shift2
  rw [wk_total, wk_total]
  exact .lam ha (.lam (evalTyped hp) v)

theorem baseTyped (hz : Judges Γ z (total a p)) :
    Judges Γ (base a p z) (baseType a p z) :=
  (Judges.split hz (baseMotiveTyped ha hp) (baseCaseTyped ha hp)).conv
    (baseTypeTyped ha hp hz) (baseBeta _ _ _)

theorem moveTypeTyped (hz : Judges Γ z (total a p)) (hy : Judges Γ y a)
    (hq : Judges Γ q (.two .ident (point a p z) y)) :
    Judges Γ (moveType j a p z y q) (.univ (max i j)) := by
  have f := fstTyped ha hp
  have c := carryTyped ha hp (f.applyFn hz) (secondAt ha hp hz) hy hq
  exact .ident (overTyped ha hp hy) (embedTyped ha hp hy c)
    (pairFiber (totalTyped ha hp) ha f hy hz hq)

theorem moveTyped (hz : Judges Γ z (total a p)) (hy : Judges Γ y a)
    (hq : Judges Γ q (.two .ident (point a p z) y)) :
    Judges Γ (move i j a p z y q) (moveType j a p z y q) := by
  let t := point a p z
  have m := (fstTyped ha hp).applyFn hz
  have s := alongLift hz a t
  have r := alongPath Γ a t
  unfold shift2 at s
  rw [wk_total, wk_total] at s
  have w (a p z : Expr) : (point a p z).wk 0 = point (a.wk 0) (p.wk 0) (z.wk 0) := by
    simp only [wk_subst, point, sub_fst, sub]
  unfold shift2 t at r
  rw [w,w] at r
  have v := moveTypeTyped (alongLift ha a t) (alongFn hp a t) s (alongPoint Γ a t) r
  rw [← feedMove]
  refine pathRecTyped ha m v ?_ hy hq
  rw [feedMove]
  have e := moveTypeTyped ha hp hz m (.refl m)
  exact (baseTyped ha hp hz).conv e (.two (embedCongr _ _ (.refl _)
    (transportRefl _ _ _ _ _).symm) (.refl _))

theorem embedGetTyped (hy : Judges Γ y a) (hz : Judges Γ z (over a p y)) :
    Judges Γ (embedGet i j a p y z) (.two .ident (embed a p y (get j a p y z)) z) := by
  have h := moveTyped ha hp (.fst hz) hy (pathOfFiber hz)
  have w := overTyped ha hp hy
  have u := embedTyped ha hp hy (getTyped ha hp hy hz)
  exact w.concat u (repackTyped w hz) hz h
    (repackPathTyped (totalTyped ha hp) (FlatFiber.fiberBodyTyped (totalTyped ha hp) ha
      (fstTyped ha hp) hy) hz)

end
end RSTT.FlatParameters.Display
