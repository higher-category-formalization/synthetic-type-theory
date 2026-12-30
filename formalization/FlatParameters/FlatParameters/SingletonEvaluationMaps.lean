import FlatParameters.SingletonMap
import FlatParameters.MixedApply

/-! Evaluate a dependent family map at the center. Extend a single function by transport along the contraction. -/
namespace RSTT.FlatParameters.Derivation.SingletonMap
open TT
open Diagram38.Interval (X center walk xTyped centerTyped walkAt)
open RelativeGluing (Map sub_Map mapping)
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
set_option pp.maxSteps 1500

variable {Γ : Env} {a b h g z p : Expr}
def cell (a b z : Expr) := (Expr.two .app a z).fn (.two .app b z)
def functions (a b : Expr) := cell a b center
def family (a b : Expr) := (Display.eval a).fn (Display.eval b)
def ev (a b : Expr) := Expr.bind .lam (Map X a b) (.two .app (.var 0) center)
def move (a b g z p : Expr) := RSTT.FlatParameters.transport 0 X center (family a b) g z p
def spread (a b g : Expr) :=
  Expr.bind .lam X (move (a.wk 0) (b.wk 0) (g.wk 0) (.var 0) (.two .app walk (.var 0)))
def extend (a b : Expr) :=
  Expr.bind .lam (functions a b) (spread (a.wk 0) (b.wk 0) (.var 0))

theorem sub_functions (s : Sub) (a b : Expr) :
    sub s (functions a b) = functions (sub s a) (sub s b) := by
  simp only [functions,cell,sub_fn,sub]; rfl
theorem sub_family (s : Sub) (a b : Expr) :
    sub (lift s) (family a b) = family (sub s a) (sub s b) := by
  simp only [family,Display.eval,sub_fn,sub,sub_wk]; rfl
theorem sub_ev (s : Sub) (a b : Expr) : sub s (ev a b) = ev (sub s a) (sub s b) := by
  simp only [ev,sub,sub_Map]; rfl
theorem sub_move (s : Sub) (a b g z p : Expr) :
    sub s (move a b g z p) = move (sub s a) (sub s b) (sub s g) (sub s z) (sub s p) := by
  rw [move,transport_sub,sub_family]
  rfl
theorem sub_spread (s : Sub) (a b g : Expr) :
    sub s (spread a b g) = spread (sub s a) (sub s b) (sub s g) := by
  simp only [spread,sub,sub_move,sub_wk]; rfl
theorem sub_extend (s : Sub) (a b : Expr) :
    sub s (extend a b) = extend (sub s a) (sub s b) := by
  simp only [extend,sub,sub_spread,sub_wk,sub_functions]; rfl

theorem atCell (a b z : Expr) : Expr.subst 0 z (family a b) = cell a b z := by
  rw [family,← sub_replace,sub_fn,sub_replace,sub_replace,Display.evalBeta,Display.evalBeta]
  rfl
theorem evBeta (a b h : Expr) : Conv (.two .app (ev a b) h) (.two .app h center) := .beta
theorem extendBeta (a b g : Expr) : Conv (.two .app (extend a b) g) (spread a b g) := by
  refine .trans .beta ?_
  rw [← sub_replace,sub_spread,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk]
  exact .refl _
theorem spreadBeta (a b g z : Expr) :
    Conv (.two .app (spread a b g) z) (move a b g z (.two .app walk z)) := by
  refine .trans .beta ?_
  rw [← sub_replace,sub_move,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk,
    sub_replace,Expr.sub_wk]
  exact .refl _

variable (ha : Judges Γ a (X.fn (.univ 0))) (hb : Judges Γ b (X.fn (.univ 0)))
include ha hb

theorem cellTyped (hz : Judges Γ z X) : Judges Γ (cell a b z) (.univ 0) :=
  (ha.applyFn hz).fn (hb.applyFn hz)
theorem functionsTyped : Judges Γ (functions a b) (.univ 0) := cellTyped ha hb (centerTyped Γ)
theorem familyTyped : Judges (Γ.bind X) (family a b) (.univ 0) :=
  (Display.evalTyped ha).fn (Display.evalTyped hb)
theorem mapSort : Judges Γ (Map X a b) (.univ 1) :=
  .pi (xTyped Γ) (familyTyped ha hb)
theorem evTyped : Judges Γ (ev a b) ((Map X a b).fn (functions a b)) := by
  have h := Judges.here (Γ:=Γ) (a:=Map X a b)
  simp only [wk_subst,sub_Map] at h
  rw [Expr.fn,wk_subst,sub_functions]
  exact .lam (mapSort ha hb) (mapping h (centerTyped _))
theorem moveTyped (hg : Judges Γ g (functions a b)) (hz : Judges Γ z X)
    (hp : Judges Γ p (.two .ident center z)) : Judges Γ (move a b g z p) (cell a b z) := by
  rw [← atCell]
  exact (xTyped Γ).transport (centerTyped Γ) (familyTyped ha hb)
    (by rw [atCell]; exact hg) hz hp
theorem spreadTyped (hg : Judges Γ g (functions a b)) :
    Judges Γ (spread a b g) (Map X a b) := by
  have e := hg.wk X
  simp only [wk_subst,sub_functions] at e
  have k : Judges (Γ.bind X) (.var 0) X := .here
  rw [← wk_subst a, ← wk_subst b, ← wk_subst g] at e
  exact .lam (xTyped Γ) (moveTyped (ha.wkFn X) (hb.wkFn X) e k (walkAt k))
theorem extendTyped : Judges Γ (extend a b) ((functions a b).fn (Map X a b)) := by
  have h := Judges.here (Γ:=Γ) (a:=functions a b)
  simp only [wk_subst,sub_functions] at h
  rw [← wk_subst a,← wk_subst b] at h
  rw [Expr.fn,wk_subst,sub_Map,← wk_subst a,← wk_subst b]
  exact .lam (functionsTyped ha hb) (spreadTyped (ha.wkFn _) (hb.wkFn _) h)

end RSTT.FlatParameters.Derivation.SingletonMap
