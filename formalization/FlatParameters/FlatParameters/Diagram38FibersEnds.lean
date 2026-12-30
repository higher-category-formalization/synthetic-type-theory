import FlatParameters.Diagram38

/-! The two endpoint evaluations take values in pairs of actual classifier maps. -/
namespace RSTT.FlatParameters.Derivation.Diagram38.Fibers
open TT
open LICS.Mode
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

open RelativeGluing (Product sub_Product productTyped)
open Glue36.Applied (args)
variable {Γ : Env} {x d r u v : Expr}

def ends (x : Expr) := Products.pairOf (x.fn TT.cat) (x.fn TT.cat)
def pair (x u v : Expr) := Expr.pack (ends x) u v
def axis (x : Expr) (j : Bool) := Expr.bind .lam x
  (.pack (Product (x.wk 0)) (.var 0) (FlatParameters.Directed.endpoint j))
def atInput (x d : Expr) := pair x (after x d (axis x false)) (after x d (axis x true))
def atTarget (x r : Expr) := pair x (.one .fst (.one .fst (.one .snd r)))
  (.one .fst (.one .fst (.one .snd (.one .snd r))))
def p (x : Expr) := Expr.bind .lam (input x) (atInput (x.wk 0) (.var 0))
def q (x : Expr) := Expr.bind .lam (target x) (atTarget (x.wk 0) (.var 0))

theorem sub_ends (s : Sub) (x : Expr) : sub s (ends x) = ends (sub s x) := by
  rw [ends,Products.sub_pairOf,sub_fn,constSub _ (Categories.categoryTyped .empty)]; rfl
theorem sub_pair (s : Sub) (x u v : Expr) :
    sub s (pair x u v) = pair (sub s x) (sub s u) (sub s v) := by
  rw [pair,sub,sub_ends]; rfl
theorem sub_axis (s : Sub) (x : Expr) (j : Bool) : sub s (axis x j) = axis (sub s x) j := by
  rw [axis,sub,sub,sub_Product,sub_wk,FlatParameters.Directed.sub_endpoint]; rfl
theorem sub_atInput (s : Sub) (x d : Expr) :
    sub s (atInput x d) = atInput (sub s x) (sub s d) := by
  simp only [atInput,sub_pair,sub_after,sub_axis]
theorem sub_atTarget (s : Sub) (x r : Expr) :
    sub s (atTarget x r) = atTarget (sub s x) (sub s r) := by
  simp only [atTarget,sub_pair,sub]
theorem sub_p (s : Sub) (x : Expr) : sub s (p x) = p (sub s x) := by
  rw [p,sub,sub_input,sub_atInput,sub_wk]; rfl
theorem sub_q (s : Sub) (x : Expr) : sub s (q x) = q (sub s x) := by
  rw [q,sub,sub_target,sub_atTarget,sub_wk]; rfl

theorem endsTyped (hx : Judges Γ x (.univ 1)) : Judges Γ (ends x) (.univ 1) :=
  Products.pairTyped (hx.fn (Categories.categoryTyped _)) (hx.fn (Categories.categoryTyped _))
theorem pairTyped (hx : Judges Γ x (.univ 1)) (hu : Judges Γ u (x.fn TT.cat))
    (hv : Judges Γ v (x.fn TT.cat)) : Judges Γ (pair x u v) (ends x) :=
  Cocart.putTyped (hx.fn (Categories.categoryTyped _)) (hx.fn (Categories.categoryTyped _)) hu hv
theorem axisTyped (hx : Judges Γ x (.univ 1)) (j : Bool) :
    Judges Γ (axis x j) (x.fn (Product x)) := by
  rw [Expr.fn,wk_subst,sub_Product,← wk_subst]
  refine .lam hx (.pack (productTyped (hx.wk x)) .here ?_)
  cases j
  · exact .basic .lo
  · exact .basic .hi
theorem inputEnds (hx : Judges Γ x (.univ 1)) (hd : Judges Γ d (input x)) :
    Judges Γ (atInput x d) (ends x) :=
  pairTyped hx (hx.after hd (axisTyped hx false)) (hx.after hd (axisTyped hx true))
theorem targetEnds (hx : Judges Γ x (.univ 1)) (hr : Judges Γ r (target x)) :
    Judges Γ (atTarget x r) (ends x) :=
  pairTyped hx (dataOf hr).fst.fst (Categories.tailTyped (dataOf hr)).fst.fst
theorem pTyped (hx : Judges Γ x (.univ 1)) : Judges Γ (p x) ((input x).fn (ends x)) := by
  have z := Judges.here (Γ:=Γ) (a:=input x)
  rw [wk_subst,sub_input,← wk_subst] at z
  rw [Expr.fn,wk_subst,sub_ends,← wk_subst]
  exact .lam (inputTyped hx) (inputEnds (hx.wk _) z)
theorem qTyped (hx : Judges Γ x (.univ 1)) : Judges Γ (q x) ((target x).fn (ends x)) := by
  have z := Judges.here (Γ:=Γ) (a:=target x)
  rw [wk_subst,sub_target,← wk_subst] at z
  rw [Expr.fn,wk_subst,sub_ends,← wk_subst]
  exact .lam (targetTyped hx) (targetEnds (hx.wk _) z)

theorem pBeta (x d : Expr) : Conv (.two .app (p x) d) (atInput x d) := by
  apply Conv.trans .beta
  rw [← sub_replace,sub_atInput,sub_replace,Expr.sub_wk]; exact .refl _
theorem qBeta (x r : Expr) : Conv (.two .app (q x) r) (atTarget x r) := by
  apply Conv.trans .beta
  rw [← sub_replace,sub_atTarget,sub_replace,Expr.sub_wk]; exact .refl _
end RSTT.FlatParameters.Derivation.Diagram38.Fibers
