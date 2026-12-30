import FlatParameters.Stability

/-! Comparison of ♭(fiber f y) with the fiber of ♭f at ♭y.
The two directions act on arbitrary open terms. -/
namespace RSTT.FlatParameters
open TT LICS.Mode
variable {Γ : Env} {a b f x y z t q p : Expr} {i j : Nat}

theorem flatRec (ha : Judges (Γ.lock flat) a (.univ i)) (hb : Judges Γ b (.univ j))
    (ht : Judges (Γ.snoc flat a) t (b.wk 0)) (hz : Judges Γ z (.one .flat a)) :
    Judges Γ (.bind .letFlat z t) b := by
  have e := Judges.letFlat (LICS.Mode.refl plain) ha (hb.wk (.one .flat a))
    (by rw [branch_wk]; exact ht : Judges (Γ.snoc flat a) t _) hz
  rw [Expr.sub_wk] at e
  exact e

theorem pairFiber (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j))
    (hf : Judges Γ f (a.fn b)) (hy : Judges Γ y b) (hx : Judges Γ x a)
    (hp : Judges Γ p (.two .ident (.two .app f x) y)) :
    Judges Γ (.pack (fiber a f y) x p) (fiber a f y) := by
  refine Judges.pack (fiberTyped ha hb hf hy) hx ?_
  simp only [Expr.subst, Expr.sub_wk]; exact hp

theorem pathOfFiber (hz : Judges Γ z (fiber a f y)) :
    Judges Γ (.one .snd z) (.two .ident (.two .app f (.one .fst z)) y) := by
  have t := Judges.snd hz
  simp only [Expr.subst, Expr.sub_wk] at t
  exact t

theorem wk_fiber (a f y : Expr) :
    (fiber a f y).wk 0 = fiber (a.wk 0) (f.wk 0) (y.wk 0) := by
  rw [wk_subst, sub_fiber, wk_subst, wk_subst, wk_subst]

namespace FlatFiber

def left (a f y : Expr) := Expr.one .flat (fiber a f y)
def right (a f y : Expr) := fiber (.one .flat a) (.one .mapFlat f) (.one .introFlat y)
def eqAt (f y z : Expr) :=
  Expr.two .ident (.two .app (.one .mapFlat f) z) (.one .introFlat y)

theorem wk_left (a f y : Expr) :
    (left a f y).wk 0 = left (a.wk 0) (f.wk 0) (y.wk 0) := by
  rw [left, Expr.wk, wk_fiber]; rfl

theorem wk_right (a f y : Expr) :
    (right a f y).wk 0 = right (a.wk 0) (f.wk 0) (y.wk 0) := wk_fiber _ _ _

def forwardPair (a f y x p : Expr) :=
  Expr.pack (right a f y) (.one .introFlat x)
    (inverseTerm (.two .flatId (.two .app f x) y) p)

def forwardBox (a f y t : Expr) :=
  forwardPair a f y (.one .fst t) (.one .introFlat (.one .snd t))

def forwardAt (a f y z : Expr) :=
  Expr.bind .letFlat z (forwardBox (a.wk 0) (f.wk 0) (y.wk 0) (.var 0))

def forward (a f y : Expr) :=
  Expr.bind .lam (left a f y) (forwardAt (a.wk 0) (f.wk 0) (y.wk 0) (.var 0))

def pairMap (a f y x : Expr) :=
  Expr.bind .lam (.two .ident (.two .app f x) y)
    (.pack ((fiber a f y).wk 0) (x.wk 0) (.var 0))

def backBox (j : Nat) (a b f y x : Expr) :=
  after (pathSource (.two .app f x) y) (.one .mapFlat (pairMap a f y x))
    (pathMap j b (.two .app f x) y)

def backCase (j : Nat) (a b f y z : Expr) :=
  Expr.bind .letFlat z (backBox j (a.wk 0) (b.wk 0) (f.wk 0) (y.wk 0) (.var 0))

def backAt (j : Nat) (a b f y z : Expr) :=
  Expr.two .app (backCase j a b f y (.one .fst z)) (.one .snd z)

def back (j : Nat) (a b f y : Expr) :=
  Expr.bind .lam (right a f y)
    (backAt j (a.wk 0) (b.wk 0) (f.wk 0) (y.wk 0) (.var 0))

def backMotive (a f y : Expr) :=
  (eqAt (f.wk 0) (y.wk 0) (.var 0)).fn ((left a f y).wk 0)

theorem backMotive_inst (a f y z : Expr) :
    Expr.subst 0 z (backMotive a f y) = (eqAt f y z).fn (left a f y) := by
  rw [backMotive, ← sub_replace, sub_fn, sub_replace, sub_replace, Expr.sub_wk]
  simp only [eqAt, Expr.subst, Expr.sub_wk]; rfl

theorem backMotive_branch (a f y : Expr) :
    branch (backMotive a f y) =
      (eqAt (f.wk 0) (y.wk 0) (.one .introFlat (.var 0))).fn ((left a f y).wk 0) := by
  have w (z : Expr) : sub boxTop (z.wk 0) = z.wk 0 := branch_wk z
  simp only [branch, backMotive, eqAt, sub_fn, sub, w]; rfl

section
variable (ha : Judges (Γ.lock flat) a (.univ i))
    (hb : Judges (Γ.lock flat) b (.univ j))
    (hf : Judges (Γ.lock flat) f (a.fn b))
    (hy : Judges (Γ.lock flat) y b)
include ha hb hf hy

theorem leftTyped : Judges Γ (left a f y) (.univ (max i j)) :=
  .flat (fiberTyped ha hb hf hy)

theorem rightTyped : Judges Γ (right a f y) (.univ (max i j)) :=
  fiberTyped (.flat ha) (.flat hb) (.mapFlat hf) (.introFlat hy)

omit ha in
theorem eqTyped (hz : Judges Γ z (.one .flat a)) : Judges Γ (eqAt f y z) (.univ j) :=
  .ident (.flat hb) ((Judges.mapFlat hf).applyFn hz) (.introFlat hy)

theorem forwardPairTyped (hx : Judges (Γ.lock flat) x a)
    (hp : Judges Γ p (pathTarget (.two .app f x) y)) :
    Judges Γ (forwardPair a f y x p) (right a f y) := by
  have w := inverseAt (Judges.flatId hb (hf.applyFn hx) hy) hp
  have h := w.conv (eqTyped hb hf hy (.introFlat hx)) (.two Conv.mapFlat.symm (.refl _))
  exact pairFiber (.flat ha) (.flat hb) (.mapFlat hf) (.introFlat hy) (.introFlat hx) h

theorem forwardBoxTyped (ht : Judges (Γ.lock flat) t (fiber a f y)) :
    Judges Γ (forwardBox a f y t) (right a f y) :=
  forwardPairTyped ha hb hf hy (.fst ht) (.introFlat (pathOfFiber ht))

theorem forwardAtTyped (hz : Judges Γ z (left a f y)) :
    Judges Γ (forwardAt a f y z) (right a f y) := by
  let w := fiber a f y
  have v : Judges ((Γ.snoc flat w).lock flat) (.var 0) (w.wk 0) := Judges.top (bottom _)
  unfold w at v
  rw [wk_fiber] at v
  refine flatRec (fiberTyped ha hb hf hy) (rightTyped ha hb hf hy) ?_ hz
  rw [wk_right]
  exact forwardBoxTyped (ha.wkLock w flat) (hb.wkLock w flat)
    (hf.lockFn w flat) (hy.wkLock w flat) v

theorem forwardTyped : Judges Γ (forward a f y) ((left a f y).fn (right a f y)) := by
  let d := left a f y
  have v := Judges.here (Γ:=Γ) (a:=left a f y)
  rw [wk_left] at v
  rw [Expr.fn, wk_right]
  exact .lam (leftTyped ha hb hf hy)
    (forwardAtTyped (ha.wkLock d) (hb.wkLock d) (hf.lockFn d) (hy.wkLock d) v)

theorem pairMapTyped (hx : Judges (Γ.lock flat) x a) :
    Judges (Γ.lock flat) (pairMap a f y x) ((Expr.two .ident (.two .app f x) y).fn (fiber a f y)) := by
  let d := Expr.two .ident (.two .app f x) y
  have v := Judges.here (Γ:=Γ.lock flat) (a:=d)
  have h := pairFiber (ha.wk d) (hb.wk d) (hf.wkFn d) (hy.wk d) (hx.wk d) v
  unfold pairMap
  rw [Expr.fn, wk_fiber]
  exact .lam (.ident hb (hf.applyFn hx) hy) h

theorem backBoxTyped (hx : Judges (Γ.lock flat) x a) :
    Judges Γ (backBox j a b f y x) ((pathSource (.two .app f x) y).fn (left a f y)) :=
  (pathSourceTyped hb (hf.applyFn hx) hy).after (.mapFlat (pairMapTyped ha hb hf hy hx))
    (pathMapTyped hb (hf.applyFn hx) hy)

theorem backCaseTyped (hz : Judges Γ z (.one .flat a)) :
    Judges Γ (backCase j a b f y z) ((eqAt f y z).fn (left a f y)) := by
  let w := Expr.one .flat a
  have m : Judges (Γ.bind w) (backMotive a f y) (.univ (max j (max i j))) :=
    (eqTyped (hb.wkLock w) (hf.lockFn w) (hy.wkLock w) (Judges.here (a:=w))).fn
      ((leftTyped ha hb hf hy).wk w)
  have v : Judges ((Γ.snoc flat a).lock flat) (.var 0) (a.wk 0) := Judges.top (bottom _)
  have k := backBoxTyped (ha.wkLock a flat) (hb.wkLock a flat)
    (hf.lockFn a flat) (hy.wkLock a flat) v
  have e := eqTyped (hb.wkLock a flat) (hf.lockFn a flat) (hy.wkLock a flat) (.introFlat v)
  rw [← backMotive_inst]
  refine Judges.letFlat (ν:=plain) (LICS.Mode.refl _) ha m ?_ hz
  rw [backMotive_branch]
  refine Judges.conv k (e.fn ((leftTyped ha hb hf hy).wk a flat)) ?_
  rw [Expr.fn, Expr.fn, wk_left a f y]
  exact .bind (.two Conv.mapFlat.symm (.refl _)) (.refl _)

theorem backAtTyped (hz : Judges Γ z (right a f y)) :
    Judges Γ (backAt j a b f y z) (left a f y) :=
  (backCaseTyped ha hb hf hy (.fst hz)).applyFn (pathOfFiber hz)

theorem backTyped : Judges Γ (back j a b f y) ((right a f y).fn (left a f y)) := by
  let d := right a f y
  have v := Judges.here (Γ:=Γ) (a:=right a f y)
  rw [wk_right] at v
  rw [Expr.fn, wk_left]
  exact .lam (rightTyped ha hb hf hy)
    (backAtTyped (ha.wkLock d) (hb.wkLock d) (hf.lockFn d) (hy.wkLock d) v)

end
end FlatFiber
end RSTT.FlatParameters
