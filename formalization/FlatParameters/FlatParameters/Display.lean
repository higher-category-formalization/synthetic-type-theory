import FlatParameters.ApplyExt
import FlatParameters.FiberComparison.Transpose

/-! The fiber of a display projection. Transport of the second
projection and pairing at the endpoint give the two directions. -/
namespace RSTT.FlatParameters.Display
open TT
variable {Γ : Env} {a p x y z u q : Expr} {i j : Nat}

def eval (p : Expr) := Expr.two .app (p.wk 0) (.var 0)
def total (a p : Expr) := Expr.bind .sigma a (eval p)
def fst (a p : Expr) := Expr.bind .lam (total a p) (.one .fst (.var 0))
def point (a p z : Expr) := Expr.two .app (fst a p) z
def over (a p y : Expr) := fiber (total a p) (fst a p) y

def embed (a p y u : Expr) :=
  Expr.pack (over a p y) (.pack (total a p) y u) (.one .refl y)

def carry (j : Nat) (a p x u y q : Expr) := transport j a x (eval p) u y q

def get (j : Nat) (a p y z : Expr) :=
  let v := Expr.one .fst z
  carry j a p (point a p v) (.one .snd v) y (.one .snd z)

theorem sub_total (s : Sub) (a p : Expr) :
    sub s (total a p) = total (sub s a) (sub s p) := by
  simp only [total, eval, sub, sub_wk]; rfl

theorem sub_fst (s : Sub) (a p : Expr) : sub s (fst a p) = fst (sub s a) (sub s p) := by
  simp only [fst, sub_total, sub]; rfl

theorem sub_over (s : Sub) (a p y : Expr) :
    sub s (over a p y) = over (sub s a) (sub s p) (sub s y) := by
  rw [over, sub_fiber, sub_total, sub_fst]; rfl

theorem sub_embed (s : Sub) (a p y u : Expr) :
    sub s (embed a p y u) = embed (sub s a) (sub s p) (sub s y) (sub s u) := by
  simp only [embed, sub, sub_over, sub_total]

theorem sub_carry (s : Sub) (j : Nat) (a p x u y q : Expr) :
    sub s (carry j a p x u y q) =
      carry j (sub s a) (sub s p) (sub s x) (sub s u) (sub s y) (sub s q) := by
  simp only [carry, transport_sub, eval, sub, sub_wk]; rfl

theorem sub_get (s : Sub) (j : Nat) (a p y z : Expr) :
    sub s (get j a p y z) = get j (sub s a) (sub s p) (sub s y) (sub s z) := by
  simp only [get, point, sub, sub_fst, sub_carry]

theorem wk_total (a p : Expr) :
    (total a p).wk 0 = total (a.wk 0) (p.wk 0) := by simp only [wk_subst, sub_total]

theorem wk_over (a p y : Expr) :
    (over a p y).wk 0 = over (a.wk 0) (p.wk 0) (y.wk 0) := by simp only [wk_subst, sub_over]

theorem evalBeta (p x : Expr) : Expr.subst 0 x (eval p) = .two .app p x := by
  rw [eval, Expr.subst, Expr.sub_wk]; rfl

theorem pointBeta (a p x u : Expr) :
    Conv (point a p (.pack (total a p) x u)) x := .trans .beta .fst

theorem overCongr {y' : Expr} (a p : Expr) (e : Conv y y') :
    Conv (over a p y) (over a p y') :=
  .bind (.refl _) (.two (.refl _) (convWk e))

theorem embedCongr {y' u' : Expr} (a p : Expr) (e : Conv y y') (h : Conv u u') :
    Conv (embed a p y u) (embed a p y' u') :=
  .pack (overCongr a p e) (.pack (.refl _) e h) (.one e)

theorem carryCongr {x' u' q' : Expr} (j : Nat) (a p y : Expr)
    (e : Conv x x') (h : Conv u u') (k : Conv q q') :
    Conv (carry j a p x u y q) (carry j a p x' u' y q') :=
  .two (.two (.two (.two (.two (.refl _) e) (.bind (.refl _)
    (.bind (.two (convWk e) (.refl _)) (.refl _)))) h) (.refl _)) k

theorem getEmbed (j : Nat) (a p y u : Expr) :
    Conv (get j a p y (embed a p y u)) u :=
  .trans (carryCongr _ _ _ _ (.trans (.two (.refl _) .fst) (pointBeta _ _ _ _))
    (.trans (.one .fst) .snd) .snd) (transportRefl _ _ _ _ _)

theorem evalTyped (hp : Judges Γ p (a.fn (.univ j))) :
    Judges (Γ.bind a) (eval p) (.univ j) :=
  (hp.wkFn a).applyFn .here

section
variable (ha : Judges Γ a (.univ i)) (hp : Judges Γ p (a.fn (.univ j)))
include ha hp

theorem totalTyped : Judges Γ (total a p) (.univ (max i j)) :=
  .sigma ha (evalTyped hp)

omit ha hp in
theorem secondTyped (hz : Judges Γ z (total a p)) :
    Judges Γ (.one .snd z) (.two .app p (.one .fst z)) := by
  have h := Judges.snd hz
  rw [evalBeta] at h
  exact h

theorem fstTyped : Judges Γ (fst a p) ((total a p).fn a) :=
  .lam (totalTyped ha hp) (.fst (Judges.here (a:=total a p)))

theorem overTyped (hy : Judges Γ y a) :
    Judges Γ (over a p y) (.univ (max i j)) := by
  have h := fiberTyped (totalTyped ha hp) ha (fstTyped ha hp) hy
  rw [Nat.max_eq_left (Nat.le_max_left _ _)] at h
  exact h

theorem pairTyped (hx : Judges Γ x a) (hu : Judges Γ u (.two .app p x)) :
    Judges Γ (.pack (total a p) x u) (total a p) := by
  refine .pack (totalTyped ha hp) hx ?_
  rw [evalBeta]; exact hu

theorem embedTyped (hy : Judges Γ y a) (hu : Judges Γ u (.two .app p y)) :
    Judges Γ (embed a p y u) (over a p y) := by
  have z := pairTyped ha hp hy hu
  have t := (fstTyped ha hp).applyFn z
  have k := (Judges.refl hy).conv (.ident ha t hy) (.two (pointBeta _ _ _ _).symm (.refl _))
  exact pairFiber (totalTyped ha hp) ha (fstTyped ha hp) hy z k

theorem carryTyped (hx : Judges Γ x a) (hu : Judges Γ u (.two .app p x)) (hy : Judges Γ y a)
    (hq : Judges Γ q (.two .ident x y)) :
    Judges Γ (carry j a p x u y q) (.two .app p y) := by
  have v := Judges.transport ha hx (evalTyped hp) (d:=u) (by rw [evalBeta]; exact hu) hy hq
  rw [evalBeta] at v
  exact v

theorem secondAt (hz : Judges Γ z (total a p)) :
    Judges Γ (.one .snd z) (.two .app p (point a p z)) :=
  (secondTyped hz).conv (hp.applyFn ((fstTyped ha hp).applyFn hz))
    (.two (.refl _) (.symm (Conv.beta (a:=total a p) (x:=.one .fst (.var 0)) (y:=z))))

theorem getTyped (hy : Judges Γ y a) (hz : Judges Γ z (over a p y)) :
    Judges Γ (get j a p y z) (.two .app p y) :=
  carryTyped ha hp ((fstTyped ha hp).applyFn (.fst hz))
    (secondAt ha hp (.fst hz)) hy (pathOfFiber hz)

theorem getEmbedTyped (hy : Judges Γ y a) (hu : Judges Γ u (.two .app p y)) :
    Judges Γ (.one .refl u) (.two .ident (get j a p y (embed a p y u)) u) :=
  (Judges.refl hu).conv (.ident (hp.applyFn hy) (getTyped ha hp hy (embedTyped ha hp hy hu)) hu)
    (.two (getEmbed _ _ _ _ _).symm (.refl _))

end
end RSTT.FlatParameters.Display
