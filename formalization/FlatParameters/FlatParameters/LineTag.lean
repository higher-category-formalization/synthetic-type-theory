import FlatParameters.LineGrouping

namespace RSTT.FlatParameters.Derivation.LineInduction
open TT TT.Form TT.Induction Disjunction
open SectionProduct (column product lifts sends eachColumn transformation mapRow liftAll)
open RelativeGluing (rows arrow familyMap graph)
open GluingHorn (mapTo)
open ProductLine (inputs output endMap acts passage compareRule bridge test)
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

def ctx := (Scope.empty.bind (.univ 0)).bind (goal (free 0) 1)
def generic := close (free 0) (free 1) 2
theorem tagChecked : Every ctx.env generic (.univ 1) := by
  have h := ((check (colimits 110) ctx (embed generic) (.univ 1)).get
    (by decide +kernel)).down
  rw [raw_embed] at h
  exact h
theorem closeTyped {Γ : Env} {w : Expr} (hw : Judges Γ w (goal I 0)) :
    Judges Γ (Expr.subst 0 w (sub (lift (replaceAt 0 (I 0))) generic)) (.univ 1) := by
  have h : Rises 0 ctx.env ((Γ.bind (.univ 0)).bind (goal (free 0) 1)) :=
    Rises.snoc (Rises.snoc (Rises.empty 0 Γ) (.univ 0)) (goal (free 0) 1)
  have s : SubOK (Γ.bind (.univ 0)) Γ (replaceAt 0 (I 0)) :=
    SubOK.single (μ:=.plain) (.basic .interval)
  have k : Judges ((Γ.bind (.univ 0)).bind (goal (free 0) 1)) generic (.univ 1) := tagChecked h
  have e := k.replace (s.under (μ:=.plain))
  exact e.inst hw

end RSTT.FlatParameters.Derivation.LineInduction
