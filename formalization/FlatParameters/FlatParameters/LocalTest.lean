import FlatParameters.SliceComputation
import FlatParameters.DecodedCategory
import FlatParameters.PointProperties

/-! The open type of a closure rule on gluing a display projection. -/

namespace RSTT.FlatParameters.Directed
open TT Categories
set_option maxRecDepth 20000
set_option maxHeartbeats 1700000

def combined (c f k : Expr) :=
  Expr.bind .sigma c ((k.wk 0).fn (Display.over (c.wk 0) (f.wk 0) (.var 0)))
def atIndex (h c f k : Expr) :=
  (Expr.two .app h c).fn ((Display.sections c h f).fn (.two .app h (combined c f k)))
def atDisplay (h c f : Expr) :=
  Expr.bind .pi U (atIndex (h.wk 0) (c.wk 0) (f.wk 0) (.var 0))
def atBase (h c : Expr) :=
  Expr.bind .pi (c.fn U) (atDisplay (h.wk 0) (c.wk 0) (.var 0))
def law (h : Expr) := Expr.bind .pi U (atBase (h.wk 0) (.var 0))

theorem sub_combined (s : Sub) (c f k : Expr) :
    sub s (combined c f k) = combined (sub s c) (sub s f) (sub s k) := by
  simp only [combined,sub,sub_fn,Display.sub_over,sub_wk]; rfl

theorem sub_atIndex (s : Sub) (h c f k : Expr) :
    sub s (atIndex h c f k) = atIndex (sub s h) (sub s c) (sub s f) (sub s k) := by
  simp only [atIndex,sub,sub_fn,sub_combined,Display.sub_sections]

theorem sub_atDisplay (s : Sub) (h c f : Expr) :
    sub s (atDisplay h c f) = atDisplay (sub s h) (sub s c) (sub s f) := by
  simp only [atDisplay,sub,sub_atIndex,sub_wk]; rfl

theorem sub_atBase (s : Sub) (h c : Expr) :
    sub s (atBase h c) = atBase (sub s h) (sub s c) := by
  simp only [atBase,sub,sub_fn,sub_atDisplay,sub_wk]; rfl

variable {Γ : Env} {h c f k l : Expr}

theorem combinedTyped (hc : Judges Γ c U) (hf : Judges Γ f (c.fn U))
    (hk : Judges Γ k U) : Judges Γ (combined c f k) U :=
  .sigma (i:=0) (j:=0) hc ((hk.wk c).fn (Display.overTyped (hc.wk _) (hf.wkFn _) .here))

theorem atIndexTyped (hh : Judges Γ h (U.fn U)) (hc : Judges Γ c U)
    (hf : Judges Γ f (c.fn U)) (hk : Judges Γ k U) : Judges Γ (atIndex h c f k) U :=
  (hh.applyFn hc).fn ((Display.sectionsTyped hc hh hf).fn
    (hh.applyFn (combinedTyped hc hf hk)))

theorem atDisplayTyped (hh : Judges Γ h (U.fn U)) (hc : Judges Γ c U)
    (hf : Judges Γ f (c.fn U)) : Judges Γ (atDisplay h c f) (.univ 1) :=
  .pi (i:=1) (j:=0) (.typeU 0)
    (atIndexTyped (hh.wkFn _) (hc.wk _) (hf.wkFn _) .here)

theorem atBaseTyped (hh : Judges Γ h (U.fn U)) (hc : Judges Γ c U) :
    Judges Γ (atBase h c) (.univ 1) := by
  have u := Judges.here (Γ:=Γ) (a:=c.fn U)
  rw [wk_fn] at u
  exact .pi (i:=1) (j:=1) (hc.fn (.typeU 0)) (atDisplayTyped (hh.wkFn _) (hc.wk _) u)

theorem lawTyped (hh : Judges Γ h (U.fn U)) : Judges Γ (law h) (.univ 1) :=
  .pi (i:=1) (j:=1) (.typeU 0) (atBaseTyped (hh.wkFn _) .here)

theorem specialize (hl : Judges Γ l (law h)) (hc : Judges Γ c U)
    (hf : Judges Γ f (c.fn U)) (hk : Judges Γ k U) :
    Judges Γ (.two .app (evaluate l c f) k) (atIndex h c f k) := by
  have a := hl.app hc
  rw [← sub_replace,sub_atBase] at a
  simp only [sub_replace,Expr.subst,Expr.sub_wk] at a
  have b := a.app hf
  rw [← sub_replace,sub_atDisplay] at b
  simp only [sub_replace,Expr.subst,Expr.sub_wk] at b
  have d := b.app hk
  rw [← sub_replace,sub_atIndex] at d
  simp only [sub_replace,Expr.subst,Expr.sub_wk] at d
  exact d

end RSTT.FlatParameters.Directed
