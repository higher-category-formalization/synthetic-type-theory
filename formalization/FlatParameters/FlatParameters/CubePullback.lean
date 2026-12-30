import FlatParameters.CubeReduction

/-! Pull back the hypotheses on a map along an arbitrary family of
targets q : C → B. This avoids any assumption about a total family
of globally chosen lifts. -/
namespace RSTT.FlatParameters.Detection
open TT LICS.Mode
variable {Γ : Env} {a b c f q h e t g u v x : Expr}

def pull (a c f q : Expr) := Expr.bind .lam c
  (fiber (a.wk 0) (f.wk 0) (Display.eval q))
def localLifts (a c f q : Expr) := FlatPi.pi c
  (fiber (a.wk 0) (f.wk 0) (Display.eval q))
def pullAt (a b f q h g u v : Expr) :=
  let l := after I q g
  inverseTerm (.one .snd (compare a b f l)) (atLine h l u v)
def pullLine (a b c f q h g : Expr) :=
  let p := pull a c f q
  let s := Expr.two .app p (.two .app g lo)
  let r := Expr.two .app p (.two .app g hi)
  Expr.bind .lam s (.bind .lam (r.wk 0)
    (pullAt (shift2 a) (shift2 b) (shift2 f) (shift2 q) (shift2 h) (shift2 g) (.var 1) (.var 0)))
def pullClosed (a b c f q h : Expr) := Expr.bind .lam c.power
  (pullLine (a.wk 0) (b.wk 0) (c.wk 0) (f.wk 0) (q.wk 0) (h.wk 0) (.var 0))

theorem sub_pull (s : Sub) (a c f q : Expr) :
    sub s (pull a c f q) = pull (sub s a) (sub s c) (sub s f) (sub s q) := by
  simp only [pull,Display.eval,sub_fiber,sub,sub_wk]; rfl

theorem wk_pull (a c f q : Expr) :
    (pull a c f q).wk 0 = pull (a.wk 0) (c.wk 0) (f.wk 0) (q.wk 0) := by
  simp only [wk_subst,sub_pull]

theorem pullBeta (a c f q x : Expr) :
    Conv (.two .app (pull a c f q) x) (fiber a f (.two .app q x)) := by
  apply Conv.trans .beta
  rw [← sub_replace,sub_fiber,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk,sub_replace,
    Display.evalBeta]
  exact .refl _

theorem lineBeta (a c f q g t : Expr) :
    Conv (endAt a f (after I q g) t) (.two .app (pull a c f q) (.two .app g t)) :=
  .trans (Transpose.fiberPoint (afterBeta _ _ _ _)) (pullBeta _ _ _ _ _).symm

theorem pullEval (a c f q : Expr) :
    Conv (Display.eval (pull a c f q))
      (fiber (a.wk 0) (f.wk 0) (Display.eval q)) := by
  rw [Display.eval,wk_pull]
  exact pullBeta _ _ _ _ _

theorem liftSections (a c f g : Expr) :
    Conv (Ext.pi c (pull a c f g)) (Transpose.lifts c a f g) :=
  .bind (.refl _) (pullEval _ _ _ _)

theorem pullSupport (a c f q : Expr) :
    Conv (localLifts a c f q) (support c (pull a c f q)) :=
  .bind (.refl _) (.bind (.refl _) ((pullEval a c f q).ren (up Nat.succ)).symm)

section
variable (ha : Judges Γ a (.univ 0)) (hb : Judges Γ b (.univ 0)) (hc : Judges Γ c (.univ 0))
    (hf : Judges Γ f (a.fn b)) (hq : Judges Γ q (c.fn b))
include ha hb hc hf hq

theorem pullTyped : Judges Γ (pull a c f q) (c.fn (.univ 0)) :=
  .lam hc (fiberTyped (ha.wk c) (hb.wk c) (hf.wkFn c) ((hq.wkFn c).applyFn .here))

theorem pullUnique (he : Judges Γ e (embedding a b f)) :
    Judges Γ (after c e q) (Test.pointwise c (pull a c f q)) := by
  have k := unique (wkEmbedding he c) ((hq.wkFn c).applyFn .here)
  exact .lam hc (k.conv (Test.propTyped (Display.evalTyped (pullTyped ha hb hc hf hq)))
    (Test.propCongr (pullEval _ _ _ _).symm))

theorem pullAtTyped (hh : Judges Γ h (full a b f)) (hg : Judges Γ g c.power)
    (hu : Judges Γ u (.two .app (pull a c f q) (.two .app g lo)))
    (hv : Judges Γ v (.two .app (pull a c f q) (.two .app g hi))) :
    Judges Γ (pullAt a b f q h g u v) (Display.sections I (pull a c f q) g) := by
  have l := (Judges.basic .interval).after hq hg
  have x := hu.conv (endTyped ha hb hf l (.basic .lo)) (lineBeta _ _ _ _ _ _).symm
  have y := hv.conv (endTyped ha hb hf l (.basic .hi)) (lineBeta _ _ _ _ _ _).symm
  have t := inverseAt (equivProof (compareTyped ha hb hf l)) (run hh l x y)
  refine t.conv (Display.sectionsTyped (.basic .interval) (pullTyped ha hb hc hf hq) hg)
    (.bind (.refl _) ?_)
  rw [Display.sectionBody,wk_pull,wk_after]
  exact lineBeta _ _ _ _ _ _

theorem pullLineTyped (hh : Judges Γ h (full a b f)) (hg : Judges Γ g c.power) :
    Judges Γ (pullLine a b c f q h g) (span (pull a c f q) g) := by
  let s := Expr.two .app (pull a c f q) (.two .app g lo)
  let r := Expr.two .app (pull a c f q) (.two .app g hi)
  let w := r.wk 0
  have u := (Judges.here (Γ:=Γ) (a:=Expr.two .app (pull a c f q) (.two .app g lo))).wk w
  have v : Judges ((Γ.bind s).bind w) (.var 0)
      (shift2 (Expr.two .app (pull a c f q) (.two .app g hi))) := .here
  simp only [shift2,Expr.wk,wk_pull] at u v
  have k := pullAtTyped ((ha.wk s).wk w) ((hb.wk s).wk w) ((hc.wk s).wk w)
    ((hf.wkFn s).wkFn w) ((hq.wkFn s).wkFn w) (wkFull (wkFull hh s) w)
    (wkPower (wkPower hg s) w) u v
  have m := pullTyped ha hb hc hf hq
  have d := m.applyFn (hg.applyFn (.basic .lo))
  have z := m.applyFn (hg.applyFn (.basic .hi))
  rw [span,Expr.fn,wk_fn,Expr.fn,Display.wk_sections,Display.wk_sections,wk_pull,wk_pull]
  exact .lam d (.lam (z.wk s) k)

theorem pullClosedTyped (hh : Judges Γ h (full a b f)) :
    Judges Γ (pullClosed a b c f q h) (closed c (pull a c f q)) := by
  let w := c.power
  have g := Judges.here (Γ:=Γ) (a:=c.power)
  rw [wk_power] at g
  rw [closed,wk_pull]
  exact .lam hc.power (pullLineTyped (ha.wk w) (hb.wk w) (hc.wk w)
    (hf.wkFn w) (hq.wkFn w) (wkFull hh w) g)

end
end RSTT.FlatParameters.Detection
