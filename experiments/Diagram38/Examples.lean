import FlatParameters.Diagram38

/-! Read both endpoint names from an open input and compute the vertical map. -/
namespace RSTT.FlatParameters.Derivation.Diagram38.Client
open TT
open RelativeGluing (Product)
variable {Γ : Env} {x d : Expr}

example (hx : Judges Γ x (.univ 1)) (hd : Judges Γ d (input x)) :
    let r := output x d
    (∃ u, Judges Γ u (Categories.names x (source x r))) ∧
      ∃ v, Judges Γ v (Categories.names x (dest x r)) :=
  ⟨⟨_, (proofTyped hx hd).fst⟩, ⟨_, (Categories.tailTyped (proofTyped hx hd)).fst⟩⟩

example (x d : Expr) :
    Conv (arrow x (.one .fst (.two .app (map x) d)))
      (Glue36.Applied.alpha (Glue36.Applied.args x (decoded x d) (witness x d))) := by
  have e := convFeed (.refl x) (action x d) (arrow (.var 1) (.var 0))
  simp only [sub_arrow,sub,feed1,feed0] at e
  exact e.trans (arrowBeta x _ _)

example (hx : Judges (Γ.lock .flat) x (.univ 1)) (hd : Judges (Γ.lock .flat) d (input x)) :
    Judges Γ (FlatPi.app (forward x) d) (.one .flat (target x)) :=
  (forwardTyped hx).applyFn (.introFlat hd)
end RSTT.FlatParameters.Derivation.Diagram38.Client
