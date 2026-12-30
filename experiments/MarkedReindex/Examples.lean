import FlatParameters.MarkedReindex

/-! Pull an arbitrary classified family back twice. -/
namespace RSTT.FlatParameters.Derivation.MarkedReindexClient
open TT MarkedRows RelativeGluing
variable {Γ : Env} {x y g f u : Expr}

example (hx : Judges Γ x (.univ 1)) (hy : Judges Γ y (.univ 1))
    (hg : Judges Γ g (x.fn (.univ 0))) (hf : Judges Γ f (y.fn x))
    (hu : Judges Γ u (Categories.four x g)) :
    ∃ z, Judges Γ z (Categories.four (Product y) (pulled y (after y g f))) := by
  have a := hy.after hg hf
  obtain ⟨_,b⟩ := reindexFour hx hy hg hf a (.refl _) hu
  exact pulledFour hy a b

end RSTT.FlatParameters.Derivation.MarkedReindexClient
