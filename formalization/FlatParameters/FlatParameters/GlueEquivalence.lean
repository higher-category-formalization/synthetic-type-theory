import FlatParameters.Glue36Preserves
import FlatParameters.FamilyEndpoints

/-! LICS Corollary 37 at flat families. The map in the isEquiv test
is the one assembled from the given choice along the join line. -/
namespace RSTT.FlatParameters.Derivation.Glue36.Applied
open TT
open RelativeGluing (Product productTyped)
open TotalContraction (Detects pointwise onTotal)
open GluingHorn.LocalCut (localUnary)
set_option maxRecDepth 38000
set_option maxHeartbeats 8200000

variable {Γ : Env} {x a u w c e : Expr}

theorem equivalence (hc : Judges Γ c (localUnary 0))
    (a4 : Judges Γ e (A4.four 0)) (a5 : Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ z => ∃ k, Judges Δ k z))
    (hx : Judges (Γ.lock .flat) x (.univ 1))
    (ha : Judges (Γ.lock .flat) a ((Product x).fn (.univ 0)))
    (hu : Judges Γ u (Categories.four (Product x) a))
    (hw : Judges (Γ.lock .flat) w (Categories.coherent (Product x) a)) :
    let s := args x a w
    (∃ z, Judges Γ z (Categories.four (Product x) (B s))) ∧
    (∃ k, Judges Γ k (GlueLift.Preserves (Product x) a (B s) (map s))) ∧
    (∃ t, Judges Γ t (onTotal (Product x) a (B s) (map s))) ∧
    (∃ p, Judges Γ p (.two .ident a (B s))) := by
  have q : SubOK (Open.context .empty 1) (Γ.lock .flat) (args x a w) := assigned hx ha hw
  have t := Categories.tailTyped hu
  have i := Triangle.promoteTyped (productTyped hx.fromLock) ha.fromLock (Categories.tailTyped t).fst
  have d := forGlue (by decide) a4 hx ha hw t.fst i
  obtain ⟨⟨z,b⟩,k,h⟩ := gluePreserves hc hx.fromLock ha.fromLock hu hw.fromLock
  have j := LineInduction.lemma34 (by decide) (productTyped hx) ha (targetTyped q) (mapTyped q)
    t (Categories.tailTyped b) h a5 a6
  obtain ⟨v,f⟩ := j.mpr d
  exact ⟨⟨z,b⟩,⟨k,h⟩,⟨v,f⟩,FamilyPaths.paths (by decide)
    (productTyped hx.fromLock) ha.fromLock (targetTyped q).fromLock (mapTyped q).fromLock f⟩

theorem corollary37 (hc : Judges Γ c (localUnary 0))
    (a4 : Judges Γ e (A4.four 0)) (a5 : Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ z => ∃ k, Judges Δ k z))
    (hx : Judges (Γ.lock .flat) x (.univ 1))
    (ha : Judges (Γ.lock .flat) a ((Product x).fn (.univ 0)))
    (hu : Judges (Γ.lock .flat) u (Categories.four (Product x) a)) :
    let s := args x a (choices u)
    (∃ t, Judges Γ t (onTotal (Product x) a (B s) (map s))) ∧
    (∃ p, Judges Γ p (.two .ident a (B s))) :=
  (equivalence hc a4 a5 a6 hx ha hu.fromLock (choicesTyped hu)).2.2

theorem byDescent
    (a4 : Judges Γ e (A4.four 0)) (a5 : Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ z => ∃ k, Judges Δ k z))
    (tests : Probes.Comparison.Units Γ) (checked : Probes.Descent.checks tests)
    (hx : Judges (Γ.lock .flat) x (.univ 1))
    (ha : Judges (Γ.lock .flat) a ((Product x).fn (.univ 0)))
    (hu : Judges (Γ.lock .flat) u (Categories.four (Product x) a)) :
    let s := args x a (choices u)
    (∃ t, Judges Γ t (onTotal (Product x) a (B s) (map s))) ∧
    (∃ p, Judges Γ p (.two .ident a (B s))) := by
  obtain ⟨_,hc⟩ := Probes.Descent.locality a6 tests checked
  exact corollary37 hc a4 a5 a6 hx ha hu

end RSTT.FlatParameters.Derivation.Glue36.Applied
