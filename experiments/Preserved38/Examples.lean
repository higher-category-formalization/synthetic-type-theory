import FlatParameters.Preserved38Images

open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open TT
namespace Preserved38Examples
variable {Γ : Env} {a b q e : Expr}
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

example (hq : Judges Γ q (HomEndpoints.separate TT.cat a b).power) :
    ∃ k, Judges Γ k (GlueLift.Preserves (.basic .interval)
      (after (.basic .interval) TT.objects (Preserved38.source q))
      (after (.basic .interval) TT.objects (Preserved38.target q))
      (Preserved38.line q Fiber38.actionOp)) :=
  Preserved38.Universal.keepsRead hq

example (ha : Judges Γ a TT.cat) (hb : Judges Γ b TT.cat)
    (hq : Judges Γ q (HomEndpoints.separate TT.cat a b).power) :
    ∃ k, Judges Γ k
      (.two .ident (.two .app (Fiber38.imageAt a b) (.two .app q (.basic .lo)))
        (.two .app (Fiber38.imageAt a b) (.two .app q (.basic .hi)))) :=
  Preserved38.images ha hb hq

-- Reflect the endpoint equality using the embedding of the record map.
example (he : Judges Γ e (Detection.embedding TT.cat.power Diagram38.arrowType Edge38.read))
    (ha : Judges Γ a TT.cat) (hb : Judges Γ b TT.cat) :
    let h := Diagram38.Projection.Hom a b
    ∃ k, Judges Γ k (FlatParameters.invertible h h.power (TotalContraction.stable h)) :=
  Fiber38.ofImages he ha hb Preserved38.images

end Preserved38Examples
