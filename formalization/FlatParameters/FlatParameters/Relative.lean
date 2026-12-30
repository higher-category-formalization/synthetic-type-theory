import FlatParameters.Inverse

/-! Name the dependent transpose at an arbitrary ordinary point.
The locked family may depend on the old flat context and the new
ordinary interval power variable. -/
namespace RSTT.FlatParameters
open TT LICS.Mode
variable {Γ : Env} {a b d r x y f p : Expr} {i j : Nat}

def onMaps (d r f : Expr) :=
  let w := Expr.one .repr d
  mate r w (.bind .lam w.power
    (.two .app (f.wk 0) (.two .app (.one .eps (d.wk 0)) (.var 0))))

theorem mapsTyped (hd : Judges (Γ.lock .flat) d (.univ i))
    (hr : Judges (Γ.lock .flat) r (.univ j))
    (hf : Judges (Γ.lock .flat) f (d.fn r)) :
    Judges Γ (onMaps d r f) ((Expr.one .repr d).fn (.one .repr r)) := by
  let w := Expr.one .repr d
  have k : Judges (Γ.lock .flat) w (.univ i) := .reprT hd.again
  have v : Judges ((Γ.lock .flat).bind w.power) (.var 0) (w.wk 0).power := by
    rw [← wk_power]; exact .here
  have z := (Judges.eps (hd.again.wkLock w.power)).applyFn v
  exact mateTyped hr k (.lam k.power ((hf.wkFn w.power).applyFn z))

def relative (x d f y : Expr) :=
  fiber (.one .repr d) (onMaps d x.power f) (.two .app (unitAt x) y)

theorem relativeTyped (hx : Judges (Γ.lock .flat) x (.univ i))
    (hd : Judges (Γ.lock .flat) d (.univ j))
    (hf : Judges (Γ.lock .flat) f (d.fn x.power)) (hy : Judges Γ y x) :
    Judges Γ (relative x d f y) (.univ (max j i)) :=
  fiberTyped (.reprT hd) (.reprT hx.power) (mapsTyped hd hx.power hf)
    ((unitTyped hx).applyFn hy)

def transposeAt (x p y : Expr) :=
  let d := Expr.bind .sigma x.power p
  relative x d (.bind .lam d (.one .fst (.var 0))) y

theorem transposeAtTyped (hx : Judges (Γ.lock .flat) x (.univ i))
    (hp : Judges ((Γ.lock .flat).bind x.power) p (.univ j)) (hy : Judges Γ y x) :
    Judges Γ (transposeAt x p y) (.univ (max i j)) := by
  let d := Expr.bind .sigma x.power p
  have h := Judges.sigma hx.power hp
  have q : Judges ((Γ.lock .flat).bind d) (.var 0) (d.wk 0) := .here
  have f : Judges (Γ.lock .flat) (.bind .lam d (.one .fst (.var 0))) (d.fn x.power) :=
    .lam h (.fst q)
  have t := relativeTyped hx h f hy
  rw [Nat.max_eq_left (Nat.le_max_left i j)] at t
  exact t

theorem maps_sub (s : Sub) (d r f : Expr) :
    sub s (onMaps d r f) = onMaps (sub s d) (sub s r) (sub s f) := by
  simp only [onMaps, mate_sub, Expr.power, sub_fn, sub, sub_wk]; rfl

theorem transpose_sub (s : Sub) (x p y : Expr) :
    sub s (transposeAt x p y) = transposeAt (sub s x) (sub (lift s) p) (sub s y) := by
  simp only [transposeAt, relative, sub_fiber, maps_sub, unit_sub, Expr.power, sub_fn, sub]; rfl

def transpose (x p : Expr) := transposeAt (x.wk 0) (rename (up Nat.succ) p) (.var 0)

theorem transposeTyped (hx : Judges (Γ.lock .flat) x (.univ i))
    (hp : Judges ((Γ.lock .flat).bind x.power) p (.univ j)) :
    Judges (Γ.bind x) (transpose x p) (.univ (max i j)) := by
  have v : RenOK (Γ.lock .flat) ((Γ.bind x).lock .flat) Nat.succ :=
    RenOK.lock RenOK.weak
  have t := hp.ren (v.under (μ:=plain))
  rw [rename_succ, wk_power] at t
  exact transposeAtTyped (hx.wkLock x) t Judges.here

theorem transpose_inst (x p y : Expr) : Expr.subst 0 y (transpose x p) = transposeAt x p y := by
  have q : lift (replaceAt 0 y) ∘ up Nat.succ = Expr.var := by
    funext k
    cases k <;> simp [Function.comp_apply, lift, up, replaceAt, Expr.wk]
  rw [transpose, ← sub_replace, transpose_sub, ren_sub, q, sub_id,
    sub_replace (Expr.wk 0 x), Expr.sub_wk]
  rfl

end RSTT.FlatParameters
