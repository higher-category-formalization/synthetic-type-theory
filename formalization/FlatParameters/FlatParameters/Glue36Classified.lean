import FlatParameters.Glue36ClassifiedAxes

/-! Apply Lemmas 28 and 35 to the actual target in Lemma 36. -/
namespace RSTT.FlatParameters.Derivation.Glue36.Applied
open TT
open RelativeGluing (Product Map Glue sub_Map sub_Product sub_Glue productTyped)
open GlueLift (Preserves)
open Transpose (add)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

def choices (u : Expr) := Expr.one .snd (.one .snd (.one .snd u))
variable {Γ : Env} {x a w u c : Expr}

theorem choicesTyped (hu : Judges Γ u (Categories.four x a)) :
    Judges Γ (choices u) (Categories.coherent x a) :=
  Categories.tailTyped (Categories.tailTyped (Categories.tailTyped hu))

theorem preservesTransport (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a ((Product x).fn (.univ 0)))
    (hu : Judges Γ u (Categories.four (Product x) a))
    (hw : Judges Γ w (Categories.coherent (Product x) a)) :
    let s := args x a w
    ∃ p, Judges Γ p (Preserves x (source s) (dest s) (alpha s)) := by
  have t := Categories.tailTyped hu
  have inner := Triangle.promoteTyped (productTyped hx) ha (Categories.tailTyped t).fst
  exact outgoing hx ha t.fst inner hw

theorem classifiedWithProjection (hc : Judges Γ c (GluingHorn.LocalCut.localUnary 0))
    (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a ((Product x).fn (.univ 0)))
    (hu : Judges Γ u (Categories.four (Product x) a))
    (hw : Judges Γ w (Categories.coherent (Product x) a)) :
    let s := args x a w
    (∃ z, Judges Γ z (Categories.four (Product x) (B s))) ∧
    ∃ p, Judges Γ p (Preserves (Product x) (B s) (MarkedRows.pulled x (dest s))
      (MarkedRows.project x (source s) (dest s) (alpha s))) := by
  have d : SubOK (Open.context .empty 1) Γ (args x a w) := assigned hx ha hw
  obtain ⟨_,t⟩ := preservesTransport hx ha hu hw
  obtain ⟨_,l⟩ := axisFour d hu false
  obtain ⟨_,r⟩ := axisFour d hu true
  dsimp only
  rw [bundle_eq]
  exact MarkedRows.classified hc hx (atAxisTyped d false) (atAxisTyped d true)
    (alphaTyped d) l r t

theorem classified (hc : Judges Γ c (GluingHorn.LocalCut.localUnary 0))
    (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a ((Product x).fn (.univ 0)))
    (hu : Judges Γ u (Categories.four (Product x) a))
    (hw : Judges Γ w (Categories.coherent (Product x) a)) :
    ∃ z, Judges Γ z (Categories.four (Product x) (B (args x a w))) :=
  (classifiedWithProjection hc hx ha hu hw).1

theorem classifiedFromFour (hc : Judges Γ c (GluingHorn.LocalCut.localUnary 0))
    (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a ((Product x).fn (.univ 0)))
    (hu : Judges Γ u (Categories.four (Product x) a)) :
    ∃ z, Judges Γ z (Categories.four (Product x) (B (args x a (choices u)))) :=
  classified hc hx ha hu (choicesTyped hu)
end RSTT.FlatParameters.Derivation.Glue36.Applied
