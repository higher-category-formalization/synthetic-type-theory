import FlatParameters.Structural

/-! Type the actual composite under the flat lock, then map it
through flat. Both open arguments shift under the new binders. -/
namespace RSTT.FlatParameters
open TT LICS.Mode
variable {Γ : Env} {a b d r x y f p : Expr} {i j : Nat}

theorem Judges.here : Judges (Γ.bind a) (.var 0) (a.wk 0) :=
  .var (Env.entry_zero.mpr ⟨rfl, LICS.Mode.refl _⟩)

theorem Judges.fn (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j)) :
    Judges Γ (a.fn b) (.univ (max i j)) :=
  .pi ha (hb.wk a)

theorem Judges.power (ha : Judges Γ a (.univ i)) : Judges Γ a.power (.univ i) :=
  Judges.fn (.basic .interval) ha

theorem Judges.applyFn (hf : Judges Γ f (a.fn b)) (hx : Judges Γ x a) :
    Judges Γ (.two .app f x) b := by
  have h := hf.app hx
  rw [Expr.sub_wk] at h
  exact h

theorem Judges.wkFn (hf : Judges Γ f (a.fn b)) (d : Expr) :
    Judges (Γ.bind d) (f.wk 0) ((a.wk 0).fn (b.wk 0)) := by
  rw [← wk_fn]
  exact hf.wk d

theorem wk_power (a : Expr) : a.power.wk 0 = (a.wk 0).power :=
  wk_fn _ _

theorem Judges.fromLock (ha : Judges (Γ.lock .flat) x a) : Judges Γ x a :=
  ha.key (bottom plain)

theorem Judges.again (ha : Judges (Γ.lock .flat) x a) :
    Judges ((Γ.lock .flat).lock .flat) x a := by
  rw [Env.lock_lock]
  exact ha

theorem powerAction (hb : Judges Γ b (.univ j)) (hf : Judges Γ f (b.fn a)) :
    Judges Γ (powMap b f) (b.power.fn a.power) := by
  let I := Expr.basic .interval
  have t : Judges (Γ.bind b.power) (.var 0) (b.wk 0).power := by
    rw [← wk_power]; exact .here
  have e := (t.wkFn I).applyFn Judges.here
  have k := ((hf.wkFn b.power).wkFn I).applyFn e
  rw [Expr.fn, wk_power]
  exact .lam hb.power (.lam (.basic .interval) k)

theorem ordinaryAction (ha : Judges (Γ.lock .flat) a (.univ i)) (hb : Judges Γ b (.univ j)) :
    Judges Γ (underlying a b) ((b.fn (.one .repr a)).fn (b.power.fn a)) := by
  let D := b.fn (.one .repr a)
  let V := (b.wk 0).power
  have g : Judges (Γ.bind D) (.var 0) ((b.wk 0).fn (.one .repr (a.wk 0))) := by
    have k := Judges.here (Γ:=Γ) (a:=D)
    unfold D at k
    rw [wk_fn] at k
    exact k
  have q := powerAction ((hb.wk D).wk V) (g.wkFn V)
  have v : Judges ((Γ.bind D).bind V) (.var 0) ((b.wk 0).wk 0).power := by
    rw [← wk_power]; exact .here
  have k := (Judges.eps ((ha.wkLock D).wkLock V)).applyFn (q.applyFn v)
  rw [Expr.fn, wk_fn, wk_power]
  exact .lam (hb.fn (.reprT ha)) (.lam (hb.wk D).power k)

theorem sourceTyped (ha : Judges (Γ.lock .flat) a (.univ i))
    (hb : Judges (Γ.lock .flat) b (.univ j)) :
    Judges Γ (source a b) (.univ (max j i)) :=
  .flat (hb.fn (.reprT ha.again))

theorem targetTyped (ha : Judges (Γ.lock .flat) a (.univ i))
    (hb : Judges (Γ.lock .flat) b (.univ j)) :
    Judges Γ (target a b) (.univ (max j i)) :=
  .flat (hb.power.fn ha)

theorem actionTyped (ha : Judges (Γ.lock .flat) a (.univ i))
    (hb : Judges (Γ.lock .flat) b (.univ j)) :
    Judges Γ (action a b) ((source a b).fn (target a b)) :=
  .mapFlat (ordinaryAction ha.again hb)

theorem fiberTyped (hd : Judges Γ d (.univ i)) (hr : Judges Γ r (.univ j))
    (hf : Judges Γ f (d.fn r)) (hy : Judges Γ y r) :
    Judges Γ (fiber d f y) (.univ (max i j)) :=
  .sigma hd (.ident (hr.wk d) ((hf.wkFn d).applyFn .here) (hy.wk d))

theorem contractionTyped (hd : Judges Γ d (.univ i)) :
    Judges Γ (contraction d) (.univ i) := by
  have z := Judges.sigma hd (.pi (hd.wk d)
    (.ident ((hd.wk d).wk (d.wk 0)) ((Judges.here (Γ:=Γ) (a:=d)).wk (d.wk 0)) .here))
  rw [Nat.max_self, Nat.max_self] at z
  exact z

theorem invertibleTyped (hd : Judges Γ d (.univ i)) (hr : Judges Γ r (.univ j))
    (hf : Judges Γ f (d.fn r)) :
    Judges Γ (invertible d r f) (.univ (max j (max i j))) :=
  .pi hr (contractionTyped (fiberTyped (hd.wk r) (hr.wk r) (hf.wkFn r) .here))

theorem axiom8Typed (ha : Judges (Γ.lock .flat) a (.univ i))
    (hb : Judges (Γ.lock .flat) b (.univ j)) :
    Judges Γ (axiom8 a b) (.univ (max j i)) := by
  simpa only [axiom8, Nat.max_self] using
    invertibleTyped (sourceTyped ha hb) (targetTyped ha hb) (actionTyped ha hb)

end RSTT.FlatParameters
