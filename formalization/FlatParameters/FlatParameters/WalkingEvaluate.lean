import FlatParameters.WalkingAssemble

/-! Evaluation preserves extension along the walking edge. -/
namespace RSTT.FlatParameters.Walking
open TT Detection LICS.Mode
variable {Γ : Env} {c d w i x r α z : Expr}

def evaluateAt (c d x : Expr) := Expr.bind .lam (c.fn d).power (row (.var 0) (x.wk 0))
def witnessAt (w x z : Expr) :=
  Expr.bind .lam w (evaluate (.one .fst (z.wk 0)) (.var 0) (x.wk 0))
def localAt (w c d r α z x : Expr) :=
  Expr.pack (inv w d r (.two .app (component c α) x)) (witnessAt w x z)
    (.two .ap (evaluateAt c d x) (.one .snd z))
def evaluateAll (w c d r α z : Expr) :=
  FlatPi.lam c (localAt (w.wk 0) (c.wk 0) (d.wk 0) (r.wk 0) (α.wk 0) (z.wk 0) (.var 0))

theorem evaluateBeta (c d x α : Expr) :
    Conv (.two .app (evaluateAt c d x) α) (row α x) := by
  apply Conv.trans .beta
  rw [← sub_replace,sub_row,sub_replace,sub_replace,Expr.sub_wk]; exact .refl _

theorem wk_witnessAt (w x z : Expr) :
    (witnessAt w x z).wk 0 = witnessAt (w.wk 0) (x.wk 0) (z.wk 0) := by
  rw [wk_subst (witnessAt _ _ _)]
  simp only [witnessAt,sub,evaluate,sub_wk]
  simp only [← wk_subst]; rfl

theorem witnessBeta (w x z i : Expr) :
    Conv (.two .app (witnessAt w x z) i) (evaluate (.one .fst z) i x) := by
  apply Conv.trans .beta
  simp only [evaluate,Expr.subst,Expr.sub_wk]; exact .refl _

theorem restrictionBeta (w c d r x z : Expr) :
    Conv (.two .app (evaluateAt c d x) (.two .app (restrict w (c.fn d) r) (.one .fst z)))
      (.two .app (restrict w d r) (witnessAt w x z)) := by
  apply Conv.trans (evaluateBeta _ _ _ _)
  apply Conv.trans _ (preBeta _ _ _ _ _).symm
  refine .bind (.refl _) ?_
  rw [Expr.wk,wk_restrict,wk_witnessAt]
  exact .trans (.two (restrictAt _ _ _ _ _) (.refl _)) (witnessBeta _ _ _ _).symm

section
variable (hw : Judges Γ w (.univ 0)) (hc : Judges Γ c (.univ 0)) (hd : Judges Γ d (.univ 0))
    (hr : Judges Γ r (I.fn w)) (hα : Judges Γ α (c.fn d).power)
    (hz : Judges Γ z (total w c d r α))
include hw hc hd hr hα hz

theorem localAtTyped (hx : Judges Γ x c) :
    Judges Γ (localAt w c d r α z x) (inv w d r (.two .app (component c α) x)) := by
  let s := (c.fn d).power
  have k := Judges.here (Γ:=Γ) (a:=(c.fn d).power)
  rw [wk_power,wk_fn] at k
  have a : Judges Γ (evaluateAt c d x) (s.fn d.power) := by
    rw [Expr.fn,wk_power]
    exact .lam (hc.fn hd).power (rowAt k (hx.wk s))
  have t := Judges.fst hz
  have b : Judges Γ (witnessAt w x z) (w.fn d) := by
    have u := (t.wkFn w).applyFn (Judges.here (a:=w))
    rw [wk_fn] at u
    exact .lam hw (u.applyFn (hx.wk w))
  have l := restrictTyped hw hd hr
  have m := (componentTyped hc hα).applyFn hx
  have p := a.ap ((restrictTyped hw (hc.fn hd) hr).applyFn t) hα (pathOfFiber hz)
  exact pairFiber (hw.fn hd) hd.power l m b (p.conv (.ident hd.power (l.applyFn b) m)
    (.two (restrictionBeta _ _ _ _ _ _) (.trans (evaluateBeta _ _ _ _) (componentBeta _ _ _).symm)))

end

theorem evaluateAllTyped (hw : Judges (Γ.lock flat) w (.univ 0))
    (hc : Judges (Γ.lock flat) c (.univ 0)) (hd : Judges (Γ.lock flat) d (.univ 0))
    (hr : Judges (Γ.lock flat) r (I.fn w)) (hα : Judges (Γ.lock flat) α (c.fn d).power)
    (hz : Judges Γ z (total w c d r α)) :
    Judges Γ (evaluateAll w c d r α z) (flatComponents w c d r α) := by
  have a := hα.wkLock c flat
  rw [wk_power,wk_fn] at a
  have v := addFlat hz c
  rw [wk_total] at v
  have q := (componentTyped hc hα).lockFn c flat
  rw [wk_component,wk_power] at q
  have x : Judges ((Γ.snoc flat c).lock flat) (.var 0) (c.wk 0) := Judges.top (bottom _)
  have b := hw.wkLock c flat
  have d' := hd.wkLock c flat
  have m := restrictTyped b d' (hr.lockFn c flat)
  refine FlatPi.lamTyped (j:=0) hc (b:=fiber ((w.fn d).wk 0) ((restrict w d r).wk 0)
    (Display.eval (component c α))) ?_ ?_
  · rw [wk_fn,wk_restrict,Display.eval,wk_component]
    exact (fiberTyped (b.fn d') d'.power m (q.applyFn x)).fromLock
  · rw [wk_fn,wk_restrict,Display.eval,wk_component]
    exact localAtTyped b.fromLock (hc.wkLock c flat).fromLock d'.fromLock
      (hr.lockFn c flat).fromLock a.fromLock v x.fromLock

end RSTT.FlatParameters.Walking
