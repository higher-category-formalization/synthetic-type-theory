import FlatParameters.TotalFrame

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace TotalContraction
open RelativeGluing (Map sub_Map mapping)
open GlueLift (applyGraph arrows atBase atSource atTarget atMap)

variable {Γ : Env} {n : Nat} {x a b f z u : Expr}
def eachAt (a b f v : Expr) := invertible (.two .app a v) (.two .app b v) (.two .app f v)
def testAt (a b f : Expr) := eachAt (a.wk 0) (b.wk 0) (f.wk 0) (.var 0)
def pointwise (x a b f : Expr) := FlatPi.pi x (testAt a b f)

theorem sub_testAt (s : Sub) (a b f : Expr) :
    sub (lift s) (testAt a b f) = testAt (sub s a) (sub s b) (sub s f) := by
  simp only [testAt,eachAt,sub_invertible,sub,sub_wk]; rfl
theorem sub_pointwise (s : Sub) (x a b f : Expr) :
    sub s (pointwise x a b f) = pointwise (sub s x) (sub s a) (sub s b) (sub s f) := by
  simp only [pointwise,FlatPi.sub_pi,sub_testAt]
theorem beta (x a b f z : Expr) :
    Conv (.two .app (familyAt x a b f) z) (component a f z) := by
  apply Conv.trans .beta
  rw [← sub_replace,sub_component,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk]
  exact .refl _

theorem transfer (hn : n ≤ 1) (hx : Judges Γ x (.univ n)) (ha : Judges Γ a (x.fn (.univ 0)))
    (hb : Judges Γ b (x.fn (.univ 0))) (hf : Judges Γ f (Map x a b))
    (hz : Judges Γ z (Display.total x b)) (hu : Judges Γ u (eachAt a b f (.one .fst z))) :
    ∃ k, Judges Γ k (contraction (fiber (Display.total x a) (projection x a b f) z)) := by
  have e := (ruleTyped hx ha hb hf hn).app hz
  rw [← sub_replace,sub_implication] at e
  simp only [sub_replace,Expr.sub_wk] at e
  have d := Display.secondTyped hz
  have l := contractionTyped (fiberTyped (ha.applyFn hz.fst) (hb.applyFn hz.fst)
    (mapping hf hz.fst) d)
  have r := contractionTyped (fiberTyped (Display.totalTyped hx ha) (Display.totalTyped hx hb)
    (projectionTyped hx ha hb hf) hz)
  have q := beta x a b f z
  have p := e.conv (l.fn r) (.bind (.bind q (.bind (convWk q) (.refl _))) (.refl _))
  exact ⟨_,p.applyFn (contracts hu d)⟩

theorem weakenMap (hh : Judges (Γ.lock .flat) f (Map x a b)) (v : Expr) :
    Judges ((Γ.snoc .flat v).lock .flat) (f.wk 0) (Map (x.wk 0) (a.wk 0) (b.wk 0)) := by
  simpa only [wk_subst,sub_Map] using hh.wkLock v .flat
theorem weakenPointwise (hh : Judges Γ u (pointwise x a b f)) (v : Expr) :
    Judges (Γ.snoc .flat v) (u.wk 0) (pointwise (x.wk 0) (a.wk 0) (b.wk 0) (f.wk 0)) := by
  simpa only [wk_subst,sub_pointwise] using Detection.addFlat hh v

section
variable (ha : Judges (Γ.lock .flat) a (x.fn (.univ 0)))
  (hb : Judges (Γ.lock .flat) b (x.fn (.univ 0))) (hf : Judges (Γ.lock .flat) f (Map x a b))
include ha hb hf

theorem testAtTyped : Judges (Γ.snoc .flat x) (testAt a b f) (.univ 0) := by
  have i : Judges ((Γ.snoc .flat x).lock .flat) (.var 0) (x.wk 0) := .top (LICS.Mode.bottom _)
  exact (invertibleTyped ((ha.lockFn x .flat).applyFn i) ((hb.lockFn x .flat).applyFn i)
    (mapping (weakenMap hf x) i)).fromLock

theorem specialize (hu : Judges Γ u (pointwise x a b f)) (hz : Judges (Γ.lock .flat) z x) :
    Judges Γ (FlatPi.app u z) (eachAt a b f z) := by
  have k := FlatPi.appTyped (testAtTyped ha hb hf) hu hz
  simp only [testAt,eachAt,← sub_replace,sub_invertible,sub] at k
  simp only [sub_replace,Expr.sub_wk] at k
  exact k
end

end TotalContraction
end RSTT.FlatParameters.Derivation
