import FlatParameters.WalkingEdge

/-! Pointwise extensions give an extension into the function type.
Function extensionality is used once over objects and once over I. -/
namespace RSTT.FlatParameters.Walking
open TT Detection
variable {Γ : Env} {a b c d w f g t i x r α u : Expr}

def evaluator (d i : Expr) := Expr.bind .lam d.power (.two .app (.var 0) (i.wk 0))
def applyPath (d i t : Expr) := Expr.two .ap (evaluator d i) t
def funextTerm (a b f g t : Expr) := Ext.apply 0 a (.bind .lam a (b.wk 0)) f g t
def extension (w c u : Expr) := Expr.bind .lam w (.bind .lam (c.wk 0)
  (.two .app (.one .fst (.two .app (shift2 u) (.var 0))) (.var 1)))
def lhs (w c d r u : Expr) :=
  Expr.two .app (restrict w (c.fn d) r) (extension w c u)
def atTime (w c d r α u i : Expr) :=
  funextTerm c d (.two .app (lhs w c d r u) i) (.two .app α i)
    (.bind .lam c (applyPath (d.wk 0) (i.wk 0) (.one .snd (Display.eval u))))
def edgePath (w c d r α u : Expr) :=
  funextTerm I (c.fn d) (lhs w c d r u) α
    (.bind .lam I (atTime (w.wk 0) (c.wk 0) (d.wk 0) (r.wk 0) (α.wk 0) (u.wk 0) (.var 0)))
def assembleAll (w c d r α u : Expr) := Expr.pack (total w c d r α)
  (extension w c u) (edgePath w c d r α u)

theorem evaluatorBeta (d i f : Expr) :
    Conv (.two .app (evaluator d i) f) (.two .app f i) := by
  apply Conv.trans .beta
  rw [Expr.subst,Expr.sub_wk]; exact .refl _

theorem applyPathTyped (hd : Judges Γ d (.univ 0)) (hf : Judges Γ f d.power)
    (hg : Judges Γ g d.power) (ht : Judges Γ t (.two .ident f g)) (hi' : Judges Γ i I) :
    Judges Γ (applyPath d i t) (.two .ident (.two .app f i) (.two .app g i)) := by
  have e : Judges Γ (evaluator d i) (d.power.fn d) := by
    have h := Judges.here (Γ:=Γ) (a:=d.power)
    rw [wk_power] at h
    exact .lam hd.power (h.applyFn (hi'.wk d.power))
  exact (e.ap hf hg ht).conv (.ident hd (hf.applyFn hi') (hg.applyFn hi'))
    (.two (evaluatorBeta _ _ _) (evaluatorBeta _ _ _))

theorem extTyped (ha : Judges Γ a (.univ 0)) (hb : Judges Γ b (.univ 0))
    (hf : Judges Γ f (a.fn b)) (hg : Judges Γ g (a.fn b)) (ht : Judges Γ t (Ext.hom a f g)) :
    Judges Γ (funextTerm a b f g t) (.two .ident f g) :=
  Ext.bodyTyped ha (hb.wk a) hf hg ht

theorem sectionAt (hu : Judges Γ u (components w c d r α)) (hx : Judges Γ x c) :
    Judges Γ (.two .app u x) (inv w d r (.two .app (component c α) x)) := by
  have t := hu.app hx
  rw [← sub_replace,sub_fiber] at t
  simp only [sub_replace,Expr.subst,Expr.sub_wk] at t; exact t

theorem wkSections (hu : Judges Γ u (components w c d r α)) (z : Expr) :
    Judges (Γ.bind z) (u.wk 0)
      (components (w.wk 0) (c.wk 0) (d.wk 0) (r.wk 0) (α.wk 0)) := by
  rw [← wk_components]; exact hu.wk z

theorem wk_lhs (w c d r u : Expr) :
    (lhs w c d r u).wk 0 = lhs (w.wk 0) (c.wk 0) (d.wk 0) (r.wk 0) (u.wk 0) := by
  have k (s : Sub) : sub s (extension w c u) =
      extension (sub s w) (sub s c) (sub s u) := by
    simp only [extension,shift2,sub,sub_wk]; rfl
  simp only [wk_subst,lhs,sub,sub_restrict,sub_fn,k]

theorem lhsBeta (w c d r u i x : Expr) :
    Conv (evaluate (lhs w c d r u) i x)
      (.two .app (.one .fst (.two .app u x)) (.two .app r i)) := by
  apply Conv.trans (.two (restrictAt _ _ _ _ _) (.refl _))
  apply Conv.trans (.two .beta (.refl _))
  rw [← sub_replace,sub]
  apply Conv.trans .beta
  rw [← sub_replace,sub_sub,← feed]
  simp only [sub,feed0,feed1,feed2]; exact .refl _

section
variable (hw : Judges Γ w (.univ 0)) (hc : Judges Γ c (.univ 0)) (hd : Judges Γ d (.univ 0))
    (hr : Judges Γ r (I.fn w)) (hα : Judges Γ α (c.fn d).power)
    (hu : Judges Γ u (components w c d r α))
include hw hc hu

theorem extensionTyped : Judges Γ (extension w c u) (w.fn (c.fn d)) := by
  let z := c.wk 0
  have k := sectionAt (wkSections (wkSections hu w) z) (Judges.here (a:=z))
  rw [Expr.fn,wk_fn]
  exact .lam hw (.lam (hc.wk w) ((Judges.fst k).applyFn ((Judges.here (a:=w)).wk z)))

include hd hr
theorem lhsTyped : Judges Γ (lhs w c d r u) (c.fn d).power :=
  (restrictTyped hw (hc.fn hd) hr).applyFn (extensionTyped hw hc hu)

include hα
theorem pointTyped (hi' : Judges Γ i I) (hx : Judges Γ x c) :
    Judges Γ (applyPath d i (.one .snd (.two .app u x)))
      (.two .ident (evaluate (lhs w c d r u) i x) (evaluate α i x)) := by
  have s := sectionAt hu hx
  have m := (restrictTyped hw hd hr).applyFn (.fst s)
  have t := applyPathTyped hd m ((componentTyped hc hα).applyFn hx) (pathOfFiber s) hi'
  have l := ((lhsTyped hw hc hd hr hu).applyFn hi').applyFn hx
  have r' := (hα.applyFn hi').applyFn hx
  exact t.conv (.ident hd l r') (.two
    (.trans (restrictAt _ _ _ _ _) (lhsBeta _ _ _ _ _ _ _).symm)
    (.trans (.two (componentBeta _ _ _) (.refl _)) (rowBeta _ _ _)))

theorem atTimeTyped (hi' : Judges Γ i I) :
    Judges Γ (atTime w c d r α u i)
      (.two .ident (.two .app (lhs w c d r u) i) (.two .app α i)) := by
  refine extTyped hc hd ((lhsTyped hw hc hd hr hu).applyFn hi') (hα.applyFn hi') (.lam hc ?_)
  rw [Expr.wk,wk_lhs]
  exact pointTyped (hw.wk c) (hc.wk c) (hd.wk c) (hr.wkFn c) (wkArrow hα c)
    (wkSections hu c) (hi'.wk c) .here

theorem edgePathTyped :
    Judges Γ (edgePath w c d r α u) (.two .ident (lhs w c d r u) α) := by
  refine extTyped (.basic .interval) (hc.fn hd) (lhsTyped hw hc hd hr hu) hα
    (.lam (.basic .interval) ?_)
  rw [wk_lhs]
  exact atTimeTyped (hw.wk I) (hc.wk I) (hd.wk I) (hr.wkFn I) (wkArrow hα I)
    (wkSections hu I) .here

theorem assembleAllTyped : Judges Γ (assembleAll w c d r α u) (total w c d r α) :=
  pairFiber (hw.fn (hc.fn hd)) (hc.fn hd).power (restrictTyped hw (hc.fn hd) hr)
    hα (extensionTyped hw hc hu) (edgePathTyped hw hc hd hr hα hu)

end
end RSTT.FlatParameters.Walking
