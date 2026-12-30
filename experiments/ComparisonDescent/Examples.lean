import FlatParameters.ComparisonConclusion

open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation.GluingHorn
open RSTT.FlatParameters.Probes RSTT.TT
open Probes.Threshold Probes.Comparison
namespace ComparisonUsage

variable {Γ : Env} (u : Units Γ) (tri : Tests u (Clipped.shape 2))

-- No comparability assumption on these two ordinary inputs.
example {q i j : Expr} (three : Tests u (Clipped.shape 3))
    (hq : Judges (Γ.lock .flat) q (Transpose.cubes 2 Unary.base))
    (hi : Judges Γ i eye) (hj : Judges Γ j eye) :
    ∃ z, Judges Γ z (.two .app Unary.law (.two .app (.two .app q i) j)) := by
  refine Descent.atPoint (p:=[i,j]) u tri three hq ?_
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl
  · exact hi
  · exact hj

-- The whole seven-dimensional test uses the eighth simplex.
example (eight : Tests u (Clipped.shape 8)) :
    ∃ z, Judges (Unary.context Γ 7) z (Unary.testPoint 7) :=
  Descent.atCube 7 u tri eight

example (all : ∀ n, Tests u (Clipped.shape (n+1))) (n : Nat) :
    ∃ z, Judges Γ z (Detection.projectionTest n Unary.base Unary.law) :=
  Descent.projectionTests u all n

example {p : Expr} (all : ∀ n, Tests u (Clipped.shape (n+1)))
    (sep : Detection.SeparatesAt 1 (fun Δ x => ∃ t, Judges Δ t x))
    (hp : Judges Γ p TT.cat) :
    ∃ t, Judges Γ t
      (Categories.inner (Directed.product (.one .fst p)) (Directed.familyOn (.one .fst p))) :=
  Descent.gluing sep u all hp

end ComparisonUsage
