import FlatParameters.Diagram38Typing

/-! The dependent target of transporting a family map and its record together. -/
namespace RSTT.FlatParameters.Derivation.Diagram38.Change
open TT
open LICS.Mode
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

open RelativeGluing (Map sub_Map)
variable {Γ : Env} {x a b c d h p q r : Expr}

def body (x a b r : Expr) :=
  Expr.two .ident (R (x.wk 0) (a.wk 0) (b.wk 0) (.var 0)) (r.wk 0)
def same (x a b r : Expr) := Expr.bind .sigma (Map x a b) (body x a b r)
def seed (x a b h : Expr) :=
  Expr.pack (same x a b (R x a b h)) h (.one .refl (R x a b h))

theorem sub_body (s : Sub) (x a b r : Expr) :
    sub (lift s) (body x a b r) = body (sub s x) (sub s a) (sub s b) (sub s r) := by
  simp only [body,sub,sub_R,sub_wk]; rfl
theorem sub_same (s : Sub) (x a b r : Expr) :
    sub s (same x a b r) = same (sub s x) (sub s a) (sub s b) (sub s r) := by
  rw [same,sub,sub_Map,sub_body]; rfl
theorem sub_seed (s : Sub) (x a b h : Expr) :
    sub s (seed x a b h) = seed (sub s x) (sub s a) (sub s b) (sub s h) := by
  simp only [seed,sub,sub_same,sub_R]
theorem inst_body (x a b r h : Expr) :
    Expr.subst 0 h (body x a b r) = Expr.two .ident (R x a b h) r := by
  simp only [← sub_replace,body,sub,sub_R,show ∀ e, sub (replaceAt 0 h) (e.wk 0) = e by
    intro e; rw [sub_replace,Expr.sub_wk]]
  rfl

theorem sameTyped (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a (x.fn (.univ 0)))
    (hb : Judges Γ b (x.fn (.univ 0))) (hr : Judges Γ r (x.fn arrowType)) :
    Judges Γ (same x a b r) (.univ 1) := by
  have m : Judges Γ (Map x a b) (.univ 1) :=
    .pi hx ((Display.evalTyped ha).fn (Display.evalTyped hb))
  have z := Judges.here (Γ:=Γ) (a:=Map x a b)
  rw [wk_subst,sub_Map,← wk_subst,← wk_subst,← wk_subst] at z
  exact .sigma m (.ident ((hx.wk _).fn (arrowTypeTyped _))
    (RTyped (hx.wk _) (ha.wkFn _) (hb.wkFn _) z) (hr.wkFn _))

theorem seedTyped (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a (x.fn (.univ 0)))
    (hb : Judges Γ b (x.fn (.univ 0))) (hh : Judges Γ h (Map x a b)) :
    Judges Γ (seed x a b h) (same x a b (R x a b h)) := by
  have t := RTyped hx ha hb hh
  refine .pack (sameTyped hx ha hb t) hh ?_
  rw [inst_body]
  exact .refl t
end RSTT.FlatParameters.Derivation.Diagram38.Change
