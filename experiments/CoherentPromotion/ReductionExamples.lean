import FlatParameters.PromotionReduction

/-! Check the reduction with the explicit local-edge predicate.
The last assumption is an equation only for the underlying triangles. -/

open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open TT.Form TT.Induction Disjunction Horn Promotion Promotion.Geometry
open Promotion.Corners.Trace
set_option maxRecDepth 32000
set_option maxHeartbeats 6300000

namespace ReductionExamples

def rule :=
  all (domain I) fun d => all (rows d) fun w =>
    let a := bottom I lo d
    let q := lam (TT.dsections a) (TT.localEdge a)
    let r := Geometry.restrict I lo meet low same uniq d
    let matrix := normalized d (select d w)
    let v := lam (TT.dsections (diagonal I d)) (realize I meet matrix)
    let reconstruct := all (pathSystem I meet d) fun z =>
      arr (app q (fst (app r z))) (eq (app v (fst (snd (app r z)))) z)
    let goal := all (TT.dsections a) fun f => arr (app q f)
      (all (TT.dsections (diagonal I d)) fun g =>
        let k := Geometry.eval I a lo
        let l := Geometry.eval I (diagonal I d) lo
        all (eq (app k f) (app l g)) fun p =>
          contr (Form.fiber (pathSystem I meet d) r (Geometry.frame I lo d f g p)))
    arr (all I fun i => TT.rezk (app a i))
      (arr (all I fun i => TT.segal (app a i))
      (arr (TT.innerAt (lam I fun _ => a))
      (arr (constantValue I lo a (take d w))
      (arr (literalUnit d w) (arr reconstruct goal)))))

example (Γ : Env) : Judges Γ Extension.criterionOp (rule 0) :=
  Extension.squareRuleTyped Γ

def D := free 0
def W := free 1
def x := normalized D (select D W)
def recovery := all (pathSystem I meet D) fun t =>
  arr (TT.localEdge (bottom I lo D) (TT.side t)) (eq (realize I meet x (TT.diag t)) t)

example : Conv (Extension.reconstruction D W 2) (recovery 2) := by
  apply Conv.bind (.refl _)
  refine Conv.bind ?_ (.two ?_ (.refl _))
  · apply Conv.trans (.two (.refl _) (.one .beta))
    apply Conv.trans (.two (.refl _) .fst)
    exact .beta
  · apply Conv.trans (.two (.refl _) (.one (.one .beta)))
    apply Conv.trans (.two (.refl _) (.one .snd))
    apply Conv.trans (.two (.refl _) .fst)
    exact .beta

end ReductionExamples
