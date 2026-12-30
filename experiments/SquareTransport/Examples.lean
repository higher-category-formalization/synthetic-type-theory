import FlatParameters.SquareTransport
import FlatParameters.Glue36Classified

/-! Evaluate the identity on the chosen lift of an arbitrary decoder square. -/
namespace RSTT.FlatParameters.Derivation.SquareTransport.Client
open TT
example {Γ : Env} {q z : Expr} (hq : Judges Γ q TT.cat.power.power)
    (hz : Judges Γ z (corner TT.objects q start start)) :
    ∃ p, Judges Γ p (compare (Glue36.Applied.choices Categories.decodeConditions) q z) := by
  have t := Categories.tailTyped (Categories.decoder Γ)
  have x := Categories.categoryTyped Γ
  have a := Categories.objectsTyped Γ
  have v := Triangle.promoteTyped x a (Categories.tailTyped t).fst
  exact ⟨_,atPoint x a t.fst v (Glue36.Applied.choicesTyped (Categories.decoder Γ)) hq hz⟩

example {Γ Δ : Env} {x a u w q : Expr} {s : Sub} (hs : SubOK Γ Δ s)
    (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a (x.fn (.univ 0)))
    (hu : Judges Γ u (Categories.four x a)) (hw : Judges Γ w (Categories.coherent x a))
    (hq : Judges Γ q x.power.power) :
    ∃ p, Judges Δ p (formula (sub s a) (sub s w) (sub s q)) := by
  obtain ⟨_,k⟩ := fromFour hx ha hw hq hu
  rw [← sub_formula]
  exact ⟨_,k.replace hs⟩
end RSTT.FlatParameters.Derivation.SquareTransport.Client
