import FlatParameters.ArrowReadout
import FlatParameters.Diagram38Left
import FlatParameters.Diagram38SameName
import FlatParameters.Glue38
import FlatParameters.Diagram38Vertical

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace ArrowIdentity
open RelativeGluing (Map Product Glue)
open Diagram38 (R decode)
open Transpose (add)

open Diagram38.Reverse (named variableQ)
open GluingHorn.LocalCut (localUnary)
open TotalContraction (Detects)
variable {Γ : Env} {x q c z e : Expr}

/-- For *any* name of the glued family, reading back its arrow gives
the original record. The proof also compares the dependent labels. -/
theorem atName (hx : Judges Γ x (.univ 1)) (hq : Judges Γ q (Diagram38.target x))
    (hc : Judges Γ c (localUnary 0)) (hz : Judges Γ z (named x q)) :
    ∃ k, Judges Γ k (Diagram38.Reverse.right x z q) := by
  obtain ⟨a,v,w,p,ha,hv,hw,hp⟩ := Diagram38.vertical hx hq hc
  have r := Diagram38.recordOf hq
  have f := Diagram38.sourceTyped hx r
  have g := Diagram38.destTyped hx r
  have h := Diagram38.arrowTyped hx r
  have m := RelativeGluing.glueTyped hx f g h
  obtain ⟨_,t⟩ := readout hx f g h ha hv hw hp
  have e := (hx.fn (Diagram38.arrowTypeTyped Γ)).concat (Diagram38.decodeTyped hx m hw) (Diagram38.RTyped hx f g h) r t (Diagram38.etaTyped hx r)
  exact Diagram38.fromName hx m hw hz hq e

theorem cylinder (hc : Judges (Γ.lock .flat) c (localUnary 0))
    (a4 : Judges (Γ.lock .flat) e (Glue36.A4.four 0)) (a5 : Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ t => ∃ k, Judges Δ k t))
    (hx : Judges (Γ.lock .flat) x (.univ 1)) :
    ∃ k, Judges Γ k (Diagram38.Reverse.conclusion x) := by
  apply Diagram38.Reverse.withRight hc a4 a5 a6 hx
  intro z hz
  have t := hc.wkLock (Diagram38.target x) .flat
  rw [show (localUnary 0).wk 0 = localUnary 0 by decide +kernel] at t
  exact atName (hx.wkLock (Diagram38.target x) .flat) (variableQ Γ x) t hz

theorem byDescent (a4 : Judges (Γ.lock .flat) e (Glue36.A4.four 0)) (a5 : Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ t => ∃ k, Judges Δ k t))
    (u : Probes.Comparison.Units (Γ.lock .flat)) (b : Probes.Descent.checks u)
    (hx : Judges (Γ.lock .flat) x (.univ 1)) :
    ∃ k, Judges Γ k (Diagram38.Reverse.conclusion x) := by
  obtain ⟨_,hc⟩ := Probes.Descent.locality a6 u b
  exact cylinder hc a4 a5 a6 hx

end ArrowIdentity
end RSTT.FlatParameters.Derivation
