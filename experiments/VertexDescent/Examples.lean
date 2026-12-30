import FlatParameters.VertexConclusion

open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation.GluingHorn
open RSTT.FlatParameters.Probes RSTT.TT
open Probes.Threshold Probes.Comparison
namespace VertexUsage

-- The endpoint test detects an order on the ordinary interval.
example {Γ : Env} {f g i a b : Expr} (r : Units Γ) (e : Tests r Triangle.shape)
    (hf : Judges (Γ.lock .flat) f (eye.fn eye)) (hg : Judges (Γ.lock .flat) g (eye.fn eye))
    (h0 : Judges Γ a (below (.two .app f (.basic .lo)) (.two .app g (.basic .lo))))
    (h1 : Judges Γ b (below (.two .app f (.basic .hi)) (.two .app g (.basic .hi))))
    (hi : Judges Γ i eye) :
    ∃ z, Judges Γ z (below (.two .app f i) (.two .app g i)) :=
  edgeDetection r e hf hg ⟨a,h0⟩ ⟨b,h1⟩ hi

-- In this line all four fields of the input may depend on i.
example {Γ : Env} {q i : Expr} (r : Units Γ) (e : Tests r Triangle.shape)
    (hq : Judges (Γ.lock .flat) q (eye.fn Unary.base)) (hi : Judges Γ i eye) :
    ∃ z, Judges Γ z (.two .app Unary.law (.two .app q i)) :=
  onLine r e hq hi

example {Γ : Env} (r : Units (Unary.context Γ 1)) (e : Tests r Triangle.shape) :
    ∃ z, Judges (Unary.context Γ 1) z (Unary.testPoint 1) :=
  atEdge r e

example {Γ : Env} (r : Units (Unary.fresh Γ 0)) (e : Tests r Triangle.shape)
    (s : Units (Unary.context Γ 1)) (d : Tests s Triangle.shape) (h : higher Γ) :
    ∀ n, ∃ t, Judges Γ t (Detection.projectionTest n Unary.base Unary.law) := by
  intro n
  obtain ⟨_,w⟩ := Unary.fromCubes ((remaining r e).2 ((remainingHigher s d).2 h)) n
  exact ⟨_, Unary.testTyped n w⟩

end VertexUsage
