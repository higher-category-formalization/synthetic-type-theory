import FlatParameters.LineGeometry

namespace RSTT.FlatParameters.Derivation.ProductLine
open TT TT.Form TT.Induction Disjunction
open SectionProduct (column product lifts sends eachColumn transformation mapRow liftAll)
open RelativeGluing (rows arrow)
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

open GluingHorn (xCoord hornCode segalCode)
open RelativeGluing (atHorn rezkCode specialize)
open SectionProduct (productOp productTyped components)

def hornProduct := atHorn productOp
theorem hornTyped (Γ : Env) : Judges Γ hornProduct (indexed TT.simplex hornCode 0) := by
  have h : Judges Γ (TT.horn 0) (.univ 0) := closed (TT.checked 85 rfl) Γ
  have j : Judges Γ (TT.incl 0) ((TT.horn 0).fn (TT.simplex 0)) := closed TT.horns Γ
  have k : Judges Γ hornProduct ((all (U 0) fun t => all (arr TT.simplex (arrow t)) fun d =>
      arr (components TT.horn TT.simplex TT.incl t d)
        (RelativeGluing.orth TT.horn TT.simplex TT.incl (product TT.simplex t d))) 0) :=
    (((productTyped Γ).app h).app (Triangle.shapeTyped Γ)).app j
  exact k.conv (i:=1) (closed (TT.checked 165 (by decide +kernel)) Γ)
    (by
      iterate 2 apply Conv.bind (.refl _)
      exact .bind (.bind (.refl _) (.trans (.symm .beta) (.two RelativeGluing.onHorn (.refl _))))
        (.trans (.symm .beta) (.two RelativeGluing.onHorn (.refl _))))

theorem constantBeta : Conv (same TT.simplex hornCode 0) (segalCode 0) :=
  ((conversion _ _ 65).get (by decide +kernel)).down

def applyHorn (f : Expr) := Expr.two .app (evaluate f (TT.simplex 0) Triangle.hornTest) hornProduct
def segalProduct := applyHorn (vary 0)
def rezkProduct := Expr.two .app LocalFamilies.piProof (TT.walking 0)
def low := lam (arrow I) ShortEdges.lower
def lowerProduct := evaluate (applyHorn (pull 0)) (I 0) Triangle.row

theorem segalTyped (Γ : Env) : Judges Γ segalProduct (closedAt segalCode 0) := by
  have k : Judges Γ segalProduct (closedAt (same TT.simplex hornCode) 0) :=
    (((specialize varyChecked Γ).app (Triangle.shapeTyped Γ)).app (Triangle.hornTestTyped Γ)).app
      (hornTyped Γ)
  exact k.conv (i:=1) (closed (TT.checked 165 (by decide +kernel)) Γ)
    (by
      iterate 2 apply Conv.bind (.refl _)
      exact .bind (.bind (.refl _) (.two constantBeta (.refl _))) (.two constantBeta (.refl _)))
theorem rezkTyped (Γ : Env) : Judges Γ rezkProduct (closedAt rezkCode 0) := by
  have k := (LocalFamilies.piTyped Γ).app (closed TT.walking_typed Γ)
  refine k.conv (i:=1) (closed (TT.checked 165 (by decide +kernel)) Γ) ?_
  iterate 2 apply Conv.bind (.refl _)
  exact .bind (.bind (.refl _) (.symm .beta)) (.symm .beta)
theorem lowerBeta : Conv (along I TT.simplex xCoord hornCode 0) (low 0) := by
  apply Conv.bind (.refl _)
  exact .trans (.two (.refl _) (.bind (.refl _) (.two (.refl _) .beta))) .beta

theorem lowerTyped (Γ : Env) : Judges Γ lowerProduct (lifts I low 0) := by
  have k : Judges Γ lowerProduct (lifts I (along I TT.simplex xCoord hornCode) 0) :=
    (((((specialize pullChecked Γ).app (Triangle.shapeTyped Γ)).app (Triangle.hornTestTyped Γ)).app
      (hornTyped Γ)).app (.basic .interval)).app (Triangle.rowTyped Γ)
  exact k.conv (i:=1) (closed (TT.checked 165 (by decide +kernel)) Γ)
    (by
      iterate 2 apply Conv.bind (.refl _)
      exact .bind (.bind (.refl _) (.two lowerBeta (.refl _))) (.two lowerBeta (.refl _)))

end RSTT.FlatParameters.Derivation.ProductLine
