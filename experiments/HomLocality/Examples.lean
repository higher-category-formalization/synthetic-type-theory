import FlatParameters.HomLocality
import FlatParameters.Diagram38Separate

open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open TT LICS.Mode

namespace HomLocalityExamples
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

variable {Γ : Env} {x a b c s : Expr}

-- Small Segal types require no code input.
example (hx : Judges Γ x (.univ 0))
    (hs : Judges Γ s (Horn.segalType x)) (ha : Judges Γ a x) (hb : Judges Γ b x) :
    let h := HomEndpoints.joint x a b
    Judges Γ (HomLocality.jointOp 0 x (HomLocality.small x) s a b)
      (FlatParameters.invertible h h.power (.bind .lam h (.bind .lam (.basic .interval) (.var 1)))) :=
  HomLocality.jointSmall hx hs ha hb

-- The universe of the ambient type is independent of that of the interval.
example (hx : Judges Γ x (.univ 1)) (hc : Judges Γ c (HomLocality.codes x))
    (hs : Judges Γ s (Horn.segalType x)) (ha : Judges Γ a x) (hb : Judges Γ b x) :
    let h := HomEndpoints.separate x a b
    Judges Γ (HomLocality.separateOp 1 x c s a b)
      (FlatParameters.invertible h h.power (TotalContraction.stable h)) :=
  HomLocality.separateTyped (.inr rfl) hx hc hs ha hb

-- Test the joint endpoint fiber used by the diagram classification theorem.
example (hc : Judges Γ c (HomLocality.Grid.smallPaths (fun _ => TT.cat) 0))
    (hs : Judges Γ s (Horn.segalType TT.cat)) (ha : Judges Γ a TT.cat) (hb : Judges Γ b TT.cat) :
    let h := Diagram38.Projection.Hom a b
    Judges Γ (HomLocality.jointOp 1 TT.cat c s a b)
      (FlatParameters.invertible h h.power (TotalContraction.stable h)) := by
  rw [← Diagram38.Projection.jointCat]
  exact HomLocality.jointTyped (.inr rfl) (Categories.categoryTyped Γ) hc hs ha hb

end HomLocalityExamples
