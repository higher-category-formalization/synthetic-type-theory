import FlatParameters.Diagram38Vertical
import FlatParameters.VerticalContext

/-! The witnesses obtained from the record instantiate the open vertical argument. -/
namespace RSTT.FlatParameters.Derivation.Diagram38.Client
open TT Transpose
example {Γ : Env} {x q c : Expr}
    (hx : Judges Γ x (.univ 1)) (hq : Judges Γ q (target x))
    (hc : Judges Γ c (GluingHorn.LocalCut.localUnary 0)) :
    let r := Expr.one .fst q
    let f := source x r
    let g := dest x r
    let h := arrow x r
    ∃ a v w p, SubOK VerticalTransport.Open.scope.env Γ
      (add (add (VerticalTransport.args x f g h a v) w) p) := by
  obtain ⟨a,v,w,p,ha,hv,hw,hp⟩ := vertical hx hq hc
  have r := recordOf hq
  exact ⟨a,v,w,p,VerticalTransport.assign hx (sourceTyped hx r) (destTyped hx r)
    (arrowTyped hx r) ha hv hw hp⟩
end RSTT.FlatParameters.Derivation.Diagram38.Client
