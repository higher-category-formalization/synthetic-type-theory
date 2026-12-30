import FlatParameters.TotalGraph
import FlatParameters.TotalFlatFibers
import FlatParameters.RelativeGlueFamilies
import FlatParameters.GlueLiftGraph

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace TotalContraction
open RelativeGluing (Map sub_Map mapping)
open GlueLift (applyGraph arrows atBase atSource atTarget atMap)

variable {Γ : Env} {n : Nat} {x a b f z u : Expr}
def take (h z : Expr) := Expr.two .app h (.one .fst z)
def component (a f z : Expr) := fiber (take a z) (take f z) (.one .snd z)
def projection (x a b f : Expr) := Expr.bind .lam (Display.total x a)
  (.pack ((Display.total x b).wk 0) (.one .fst (.var 0))
    (.two .app (take (f.wk 0) (.var 0)) (.one .snd (.var 0))))
def familyAt (x a b f : Expr) := Expr.bind .lam (Display.total x b)
  (component (a.wk 0) (f.wk 0) (.var 0))
def implication (x a b f z : Expr) :=
  (contraction (.two .app (familyAt x a b f) z)).fn
    (contraction (fiber (Display.total x a) (projection x a b f) z))
def rule (x a b f : Expr) := Expr.bind .pi (Display.total x b)
  (implication (x.wk 0) (a.wk 0) (b.wk 0) (f.wk 0) (.var 0))

theorem sub_projection (s : Sub) (x a b f : Expr) :
    sub s (projection x a b f) = projection (sub s x) (sub s a) (sub s b) (sub s f) := by
  simp only [projection,take,sub,sub_wk,Display.sub_total]; rfl
theorem sub_component (s : Sub) (a f z : Expr) :
    sub s (component a f z) = component (sub s a) (sub s f) (sub s z) := by
  simp only [component,take,sub,sub_fiber]
theorem sub_familyAt (s : Sub) (x a b f : Expr) :
    sub s (familyAt x a b f) = familyAt (sub s x) (sub s a) (sub s b) (sub s f) := by
  simp only [familyAt,sub_component,sub,sub_wk,Display.sub_total]; rfl
theorem sub_implication (s : Sub) (x a b f z : Expr) :
    sub s (implication x a b f z) =
      implication (sub s x) (sub s a) (sub s b) (sub s f) (sub s z) := by
  simp only [implication,sub,sub_fn,sub_contraction,sub_fiber,sub_projection,
    sub_familyAt,Display.sub_total]
theorem sub_rule (s : Sub) (x a b f : Expr) :
    sub s (rule x a b f) = rule (sub s x) (sub s a) (sub s b) (sub s f) := by
  simp only [rule,sub,sub_implication,sub_wk,Display.sub_total]; rfl

theorem wkMap (hh : Judges Γ f (Map x a b)) (v : Expr) :
    Judges (Γ.bind v) (f.wk 0) (Map (x.wk 0) (a.wk 0) (b.wk 0)) := by
  simpa only [wk_subst,sub_Map,Env.bind] using hh.wk v

section
variable (hx : Judges Γ x (.univ n)) (ha : Judges Γ a (x.fn (.univ 0)))
  (hb : Judges Γ b (x.fn (.univ 0))) (hf : Judges Γ f (Map x a b))
include hx ha hb hf

theorem projectionTyped :
    Judges Γ (projection x a b f) ((Display.total x a).fn (Display.total x b)) := by
  let s := Display.total x a
  have v : Judges (Γ.bind s) (.var 0) (Display.total (x.wk 0) (a.wk 0)) := by
    rw [← Display.wk_total]; exact .here
  have p := (mapping (wkMap hf s) v.fst).applyFn (Display.secondTyped v)
  have k := Display.pairTyped (hx.wk s) (hb.wkFn s) v.fst p
  rw [← Display.wk_total] at k
  exact .lam (Display.totalTyped hx ha) k

theorem ruleTyped (hn : n ≤ 1) :
    Judges Γ (evaluate (evaluate (term n) x a) b f) (rule x a b f) := by
  have t : Judges Γ (term n) (arrows n (rule (.var 3) (.var 2) (.var 1) (.var 0))) := by
    have h : n = 0 ∨ n = 1 := by omega
    rcases h with rfl | rfl
    · exact smallProof.closed 0 Γ
    · exact largeProof.closed 0 Γ
  have k := applyGraph t hx ha hb hf
  rw [sub_rule,sub,sub,sub,sub,atBase,GlueLift.atSource,atTarget,GlueLift.atMap] at k
  exact k
end

end TotalContraction
end RSTT.FlatParameters.Derivation
