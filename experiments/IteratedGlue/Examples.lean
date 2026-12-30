import FlatParameters.IteratedGlue

/-! Iterate gluing on the universal decoding family, then restrict to the diagonal. -/
namespace RSTT.FlatParameters.Derivation.IteratedGlue.Client
open TT
open RelativeGluing (Product productTyped sub_Product)
def diagonal (x : Expr) := Expr.bind .lam (Product x)
  (.pack (Product (Product (x.wk 0))) (.var 0) (.one .snd (.var 0)))
theorem diagonalTyped {Γ : Env} {x : Expr} (hx : Judges Γ x (.univ 1)) :
    Judges Γ (diagonal x) ((Product x).fn (Product (Product x))) := by
  rw [Expr.fn,wk_subst,sub_Product,sub_Product,← wk_subst]
  have z := MarkedRows.fstPoint Γ x
  exact .lam (productTyped hx) (.pack (productTyped (productTyped (hx.wk _))) z z.snd)

example {Γ : Env} (sep : Detection.SeparatesAt 1 (fun Δ a => ∃ k, Judges Δ k a))
    (c : Probes.Comparison.Units Γ) (b : Probes.Descent.checks c) :
    let square := B₁ TT.cat TT.objects TT.objects TT.objects GlueLift.identity GlueLift.identity
    ∃ z, Judges Γ z (Categories.four (Product TT.cat) (after (Product TT.cat) square (diagonal TT.cat))) := by
  obtain ⟨_,h⟩ := Probes.Descent.locality sep c b
  have x := Categories.categoryTyped Γ
  have a := Categories.objectsTyped Γ
  have f := GlueLift.identityTyped Γ
  have u := Categories.decoder Γ
  have v := GlueLift.keepsIdentity Γ
  exact restriction h x a a a f f u u u v v (productTyped x) (diagonalTyped x)

example (x a b f g u i t p : Expr) :
    Conv (evaluate (bridge x a b f g) (.pack (Product x) u i) (.pack p t i))
      (evaluate g u t) :=
  .trans (bridgeBeta _ _ _ _ _ _ _) (.two (.two (.refl _) .fst) .fst)
end RSTT.FlatParameters.Derivation.IteratedGlue.Client
