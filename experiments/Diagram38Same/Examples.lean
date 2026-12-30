import FlatParameters.Diagram38SameName

/-! A classification name determines the resulting full record, even if the stored choices differ. -/
namespace RSTT.FlatParameters.Derivation.Diagram38.Client
open TT
open RelativeGluing (Product)
open Glue36

variable {Γ : Env} {x a w u r : Expr}
example (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a ((Product x).fn (.univ 0)))
    (hu : Judges Γ u (Categories.four (Product x) a))
    (hw : Judges Γ w (Categories.coherent (Product x) a))
    (hr : Judges Γ r (Categories.names (Product x) a)) :
    let q := fromFamily x a u (Applied.choices u) r
    ∃ p, Judges Γ p (.two .ident (.two .app (map x) (.one .fst r)) q) := by
  have z := Applied.choicesTyped hu
  have q := fromFamilyTyped hx ha hu z hr
  obtain ⟨_,e⟩ := sameDecodeOfFour hx ha ha hu hw z (.refl ha)
  have h := e.conv (.ident (hx.fn (arrowTypeTyped Γ)) (decodeTyped hx ha hw) (recordOf q))
    (.two (.refl _) (.symm .fst))
  exact fromName hx ha hw hr q h
end RSTT.FlatParameters.Derivation.Diagram38.Client
