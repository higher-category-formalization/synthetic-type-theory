import FlatParameters.RelativeGlueSquare
import FlatParameters.ShortEta

namespace RSTT.FlatParameters.RelativeGluingExamples
open TT Derivation Derivation.RelativeGluing
set_option maxRecDepth 26000
set_option maxHeartbeats 3200000
variable {Γ : Env} {v x f g h u w : Expr}

-- Only three conditions on each small family. The fiberwise map
-- does not need a term witnessing preservation of lifts.
example (hc : Judges Γ v (GluingHorn.LocalCut.localUnary 0))
    (hx : Judges Γ x (.univ 0)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hg : Judges Γ g (x.fn (.univ 0))) (hh : Judges Γ h (Map x f g))
    (hu : Judges Γ u (Tests x f)) (hw : Judges Γ w (Tests x g)) :
    ∃ t, Judges Γ t (Tests (Product x) (Glue x f g h)) :=
  applyTo (small hc) hx hf hg hh hu hw

-- A nonconstant example at the classifier itself.
def identity := Expr.bind .lam TT.cat (Canonical.idFn (Display.eval TT.objects))

theorem identityTyped (Γ : Env) : Judges Γ identity (Map TT.cat TT.objects TT.objects) :=
  .lam (Categories.categoryTyped Γ)
    (Canonical.idTyped (Display.evalTyped (Categories.objectsTyped Γ)))

def gluedDecoder := Glue TT.cat TT.objects TT.objects identity

example (Γ : Env) : Judges Γ gluedDecoder ((Product TT.cat).fn (.univ 0)) :=
  glueTyped (Categories.categoryTyped Γ) (Categories.objectsTyped Γ)
    (Categories.objectsTyped Γ) (identityTyped Γ)

example (hc : Judges Γ v (GluingHorn.LocalCut.localUnary 0)) :
    ∃ t, Judges Γ t (Tests (Product TT.cat) gluedDecoder) := by
  obtain ⟨_,k⟩ := forgetLifts (Categories.categoryTyped Γ)
    (Categories.objectsTyped Γ) (Categories.decoder Γ)
  exact applyTo (large hc) (Categories.categoryTyped Γ) (Categories.objectsTyped Γ)
    (Categories.objectsTyped Γ) (identityTyped Γ) k k

example (sep : Detection.SeparatesAt 1 (fun Δ x => ∃ t, Judges Δ t x))
    (a : Probes.Comparison.Units Γ) (b : Probes.Descent.checks a) :
    ∃ t, Judges Γ t (Categories.inner (Product TT.cat) gluedDecoder) :=
  squareInner sep a b (Categories.categoryTyped Γ) (Categories.objectsTyped Γ)
    (Categories.objectsTyped Γ) (identityTyped Γ) (Categories.decoder Γ) (Categories.decoder Γ)

example (Γ : Env) : Judges Γ ShortSeam.term (ShortSeam.goal 0) := ShortSeam.typed Γ
example (Γ : Env) : Judges Γ ShortSeam.etaOp (ShortSeam.etaGoal 0) := ShortSeam.etaTyped Γ
end RSTT.FlatParameters.RelativeGluingExamples
