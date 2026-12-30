import FlatParameters.Diagram38Equivalence
import FlatParameters.GlueEquivalence
import FlatParameters.Glue38Restore

/-! The decoded family of the original diagram agrees with the
gluing of the projected record, by Corollary 37. -/
namespace RSTT.FlatParameters.Derivation.Diagram38.Reverse
open TT LICS.Mode
open RelativeGluing (Product Glue productTyped glueTyped sub_Product sub_Glue)
open Categories (four names)
open GluingHorn.LocalCut (localUnary)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000
variable {Γ Δ : Env} {x q c a p z : Expr}

open TotalContraction (Detects)
variable {d e : Expr}
theorem leftAt (hc : Judges (Γ.lock flat) c (localUnary 0))
    (a4 : Judges (Γ.lock flat) e (Glue36.A4.four 0)) (a5 : Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ z => ∃ k, Judges Δ k z))
    (hx : Judges (Γ.lock flat) x (.univ 1))
    (hd : Judges (Γ.lock flat) d (input x)) :
    ∃ t, Judges (Γ.lock flat) t (left x d) := by
  have a := decodedTyped hx hd
  have w := witnessTyped hx hd
  have u := Diagram38.testsTyped hx hd
  obtain ⟨_,p⟩ := (Glue36.Applied.equivalence hc a4 a5 a6 hx.again a.again u w.again).2.2.2
  have b := gluedTyped hx ((mapTyped hx).applyFn hd)
  have r := Judges.ident ((productTyped hx).fn (.typeU 0)) a b
  exact ⟨_,p.conv r (.two (.refl _) (restoreAction x d).symm)⟩

theorem leftFresh (hc : Judges (Γ.lock flat) c (localUnary 0))
    (a4 : Judges (Γ.lock flat) e (Glue36.A4.four 0)) (a5 : Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ z => ∃ k, Judges Δ k z))
    (hx : Judges (Γ.lock flat) x (.univ 1)) :
    ∃ l, Judges ((Γ.snoc flat (input x)).lock flat) l (left (x.wk 0) (.var 0)) := by
  have h := hc.wkLock (input x) flat
  have k := a4.wkLock (input x) flat
  rw [show (localUnary 0).wk 0 = localUnary 0 by decide +kernel] at h
  rw [show (Glue36.A4.four 0).wk 0 = Glue36.A4.four 0 by decide +kernel] at k
  exact leftAt h k a5 a6 (hx.wkLock (input x) flat) (variableD Γ x)

theorem leftInverse (hc : Judges (Γ.lock flat) c (localUnary 0))
    (a4 : Judges (Γ.lock flat) e (Glue36.A4.four 0)) (a5 : Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ z => ∃ k, Judges Δ k z))
    (hx : Judges (Γ.lock flat) x (.univ 1)) (hz : Branch Γ x z) :
    ∃ l, Judges Γ l (homotopyId (.one .flat (input x)) (functor x z) (forward x)) := by
  obtain ⟨_,h⟩ := leftFresh hc a4 a5 a6 hx
  obtain ⟨_,k⟩ := leftPoint hx hz h
  exact ⟨_,extend (inputTyped hx) (functorTyped hx hz) (forwardTyped hx) k⟩

theorem withRight (hc : Judges (Γ.lock flat) c (localUnary 0))
    (a4 : Judges (Γ.lock flat) e (Glue36.A4.four 0)) (a5 : Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ z => ∃ k, Judges Δ k z))
    (hx : Judges (Γ.lock flat) x (.univ 1))
    (hr : ∀ z, Branch Γ x z →
      ∃ r, Judges ((Γ.snoc flat (target x)).lock flat) r (right (x.wk 0) z (.var 0))) :
    ∃ k, Judges Γ k (conclusion x) :=
  byGluing hx hc (leftFresh hc a4 a5 a6 hx) hr

theorem byDescent (a4 : Judges (Γ.lock flat) e (Glue36.A4.four 0)) (a5 : Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ z => ∃ k, Judges Δ k z))
    (u : Probes.Comparison.Units (Γ.lock flat)) (b : Probes.Descent.checks u)
    (hx : Judges (Γ.lock flat) x (.univ 1))
    (hr : ∀ z, Branch Γ x z →
      ∃ r, Judges ((Γ.snoc flat (target x)).lock flat) r (right (x.wk 0) z (.var 0))) :
    ∃ k, Judges Γ k (conclusion x) := by
  obtain ⟨_,hc⟩ := Probes.Descent.locality a6 u b
  exact withRight hc a4 a5 a6 hx hr

end RSTT.FlatParameters.Derivation.Diagram38.Reverse
