import FlatParameters.MarkedFinish
import FlatParameters.MarkedLineResult
import FlatParameters.MarkedApplication

/-! LICS Lemma 28. Glue along an arbitrary map of small families
that preserves coherent local edges. The actual projection to the
pullback of the target preserves those edges. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT
open RelativeGluing (Map Product Glue)
open GlueLift (Preserves)
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

variable {Γ : Env} {x f g h u v w t : Expr}

theorem lineLiftOfLocal (hc : Judges Γ v (GluingHorn.LocalCut.localUnary 0)) :
    Judges Γ (lineLiftOp (edgeOp v)) (liftRule 0) :=
  lineLiftTyped (edgeTyped hc)

theorem linePreservesOfLocal (hc : Judges Γ v (GluingHorn.LocalCut.localUnary 0)) :
    Judges Γ (linePreserveOp (edgeOp v)) (preservesRule 0) :=
  linePreserveTyped (edgeTyped hc)

theorem classified (hc : Judges Γ v (GluingHorn.LocalCut.localUnary 0))
    (hx : Judges Γ x (.univ 1)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hg : Judges Γ g (x.fn (.univ 0))) (hh : Judges Γ h (Map x f g))
    (hu : Judges Γ u (Categories.four x f)) (hw : Judges Γ w (Categories.four x g))
    (ht : Judges Γ t (Preserves x f g h)) :
    (∃ z, Judges Γ z (Categories.four (Product x) (Glue x f g h))) ∧
    (∃ k, Judges Γ k (Preserves (Product x) (Glue x f g h) (pulled x g) (project x f g h))) :=
  throughGraph (lineLiftOfLocal hc) (linePreservesOfLocal hc) hc hx hf hg hh hu hw ht

theorem classifiedByDescent (sep : Detection.SeparatesAt 1 (fun Δ a => ∃ k, Judges Δ k a))
    (c : Probes.Comparison.Units Γ) (b : Probes.Descent.checks c)
    (hx : Judges Γ x (.univ 1)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hg : Judges Γ g (x.fn (.univ 0))) (hh : Judges Γ h (Map x f g))
    (hu : Judges Γ u (Categories.four x f)) (hw : Judges Γ w (Categories.four x g))
    (ht : Judges Γ t (Preserves x f g h)) :
    (∃ z, Judges Γ z (Categories.four (Product x) (Glue x f g h))) ∧
    (∃ k, Judges Γ k (Preserves (Product x) (Glue x f g h) (pulled x g) (project x f g h))) := by
  obtain ⟨_,hc⟩ := Probes.Descent.locality sep c b
  exact classified hc hx hf hg hh hu hw ht

theorem onDecoder (sep : Detection.SeparatesAt 1 (fun Δ a => ∃ k, Judges Δ k a))
    (c : Probes.Comparison.Units Γ) (b : Probes.Descent.checks c) :
    let h := GlueLift.identity
    let d := Glue TT.cat TT.objects TT.objects h
    (∃ z, Judges Γ z (Categories.four (Product TT.cat) d)) ∧
    (∃ k, Judges Γ k (Preserves (Product TT.cat) d (pulled TT.cat TT.objects)
      (project TT.cat TT.objects TT.objects h))) :=
  classifiedByDescent sep c b (Categories.categoryTyped Γ) (Categories.objectsTyped Γ)
    (Categories.objectsTyped Γ) (GlueLift.identityTyped Γ) (Categories.decoder Γ)
    (Categories.decoder Γ) (GlueLift.keepsIdentity Γ)

end RSTT.FlatParameters.Derivation.MarkedRows
