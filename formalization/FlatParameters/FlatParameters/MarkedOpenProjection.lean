import FlatParameters.MarkedAssignmentProjection

/-! Substitute actual graph data into the projection and its statement of preservation. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction
open GlueLift (atLines decoratedOn projections ordinate bindTests markMap)
open RelativeGluing (atEach graph product family glued)
open GluingHorn (mapTo)
set_option maxRecDepth 32000
set_option maxHeartbeats 5900000


open Transpose (add)
open RelativeGluing (Map Product Glue Tests productTyped glueTyped atFirst eqZero)
open GlueLift (Selected Preserves)
variable {Γ : Env} {x f g h sf sg z l p u : Expr}

def pulled (x g : Expr) := Expr.bind .lam (Product x) (atFirst g)
def glAt (f g h : Expr) :=
  Expr.bind .sigma (atFirst g) ((eqZero.wk 0).fn
    (fiber ((atFirst f).wk 0) ((atFirst h).wk 0) (.var 0)))
def project (x f g h : Expr) := Expr.bind .lam (Product x) (.bind .lam (glAt f g h) (.one .fst (.var 0)))
theorem sub_pulled (s : Sub) (x g : Expr) : sub s (pulled x g) = pulled (sub s x) (sub s g) := by
  simp only [pulled,sub,RelativeGluing.sub_Product,atFirst,sub_wk]; rfl
theorem sub_project (s : Sub) (x f g h : Expr) :
    sub s (project x f g h) = project (sub s x) (sub s f) (sub s g) (sub s h) := by
  simp only [project,glAt,sub,RelativeGluing.sub_Product,sub_fn,sub_fiber,sub_wk,eqZero,atFirst]; rfl

def prTemplate := add (add parameters (.var 8)) (.var 9)
def projectionGoal (x f g h : Expr) :=
  sub (fourArgs (Product x) (Glue x f g h) (pulled x g) (project x f g h)) GlueLift.preservesBody
theorem prEq : sub prTemplate (Variables.projectsTo 14) =
    projectionGoal (.var 3) (.var 2) (.var 1) (.var 0) := by decide +kernel

theorem projEq (p x f g h sf sg z u : Expr) :
    sub (add (feeds LocalSelection.obligation p x f g h sf sg z) u) (Variables.projectsTo 14) =
    Preserves (Product x) (Glue x f g h) (pulled x g) (project x f g h) := by
  let s := add (add (add (add (add (add (fun _ => .univ 0) u) z) LocalSelection.obligation) p) sf) sg
  let v := add (add (add (add s x) f) g) h
  have e : sub (add (feeds LocalSelection.obligation p x f g h sf sg z) u) (Variables.projectsTo 14) =
      sub v (sub prTemplate (Variables.projectsTo 14)) := by
    rw [sub_sub]
    apply subAgree _ _ _ 14 (by decide +kernel)
    intro k h'
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => rfl
    | n+14 => omega
  rw [e,prEq,projectionGoal,sub_sub,Preserves,
    substituteGraph _ _ _ _ GlueLift.preservesBody (by decide +kernel)]
  apply subAgree _ _ _ 4 (by decide +kernel)
  intro k h'
  match k with
  | 0 => exact sub_project v (.var 3) (.var 2) (.var 1) (.var 0)
  | 1 => exact sub_pulled v (.var 3) (.var 1)
  | 2 => exact RelativeGluing.sub_Glue v (.var 3) (.var 2) (.var 1) (.var 0)
  | 3 => exact RelativeGluing.sub_Product v (.var 3)
  | n+4 => omega

theorem preservesOpen (hp : Judges Γ p (preservesRule 0))
    (hx : Judges Γ x (.univ 1)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hg : Judges Γ g (x.fn (.univ 0))) (hh : Judges Γ h (Map x f g))
    (hs : Judges Γ sf (Categories.pointSimp x f)) (ht : Judges Γ sg (Categories.pointSimp x g))
    (hz : Judges Γ z (Selected x f g h))
    (hu : Judges Γ u (Tests (Product x) (Glue x f g h))) :
    ∃ k, Judges Γ k (Preserves (Product x) (Glue x f g h) (pulled x g) (project x f g h)) := by
  have k := Categories.tailTyped hu
  have hc := Realization.allLinesTyped (Realization.inverseDataTyped .empty) (productTyped hx)
    (glueTyped hx hf hg hh) k.fst (Categories.tailTyped k)
  have e := fromOpen (σ:=Variables.projScope) (assignProjection hp hx hf hg hh hs ht hz hc) Variables.projOK
  rw [projEq] at e
  exact ⟨_,e⟩


end RSTT.FlatParameters.Derivation.MarkedRows
