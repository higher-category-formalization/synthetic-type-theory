import FlatParameters.NamedFiber
import FlatParameters.ArrowReturn
import FlatParameters.SingletonEvaluationFixed

namespace RSTT.FlatParameters.Derivation.NamedArrows
open TT
set_option maxRecDepth 35000
set_option maxHeartbeats 5900000
set_option pp.maxSteps 1000


open Diagram38.Interval (X xTyped)
open Diagram38.Projection (Hom homTyped fixedTyped diagrams diagramsTyped)
open SingletonMap (functors functorsTyped)
open GluingHorn.LocalCut (localUnary)
open TotalContraction (Detects)
variable {Γ : Env} {a b c e t : Expr}

/-- The ordinary fiber of the target over two constant names. -/
theorem atConstants (ha : Judges Γ a TT.cat) (hb : Judges Γ b TT.cat) :
    ∃ k, Judges Γ k (equivType (diagrams a b) (functors a b)) := by
  obtain ⟨_,k⟩ := compare (fixedTyped ha) (fixedTyped hb)
  exact ⟨_,Equiv.composeTyped (diagramsTyped ha hb) (SingletonMap.mapsTyped ha hb)
    (functorsTyped ha hb) k (SingletonMap.comparisonTyped ha hb)⟩

def result (a b : Expr) := equivType (.one .flat (Hom a b)) (.one .flat (functors a b))

theorem restrict (ht : Judges Γ t (Diagram38.Reverse.conclusion X))
    (ha : Judges (Γ.lock .flat) a TT.cat) (hb : Judges (Γ.lock .flat) b TT.cat) :
    ∃ k, Judges Γ k (result a b) := by
  obtain ⟨_,l⟩ := Diagram38.Projection.hom ht ha hb
  obtain ⟨_,r⟩ := atConstants ha hb
  have d := diagramsTyped ha hb
  have f := functorsTyped ha hb
  exact ⟨_,Equiv.composeTyped (.flat (homTyped ha hb)) (.flat d) (.flat f) l
    (FlatEquiv.mapTyped d f r)⟩

/-- Both sides are boxed. No rule discarding the box on Hom is used. -/
theorem boxed (hc : Judges (Γ.lock .flat) c (localUnary 0))
    (a4 : Judges (Γ.lock .flat) e (Glue36.A4.four 0)) (a5 : Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ s => ∃ k, Judges Δ k s))
    (ha : Judges (Γ.lock .flat) a TT.cat) (hb : Judges (Γ.lock .flat) b TT.cat) :
    ∃ k, Judges Γ k (result a b) := by
  obtain ⟨_,t⟩ := ArrowIdentity.cylinder hc a4 a5 a6 (xTyped _)
  exact restrict t ha hb

theorem byDescent (a4 : Judges (Γ.lock .flat) e (Glue36.A4.four 0)) (a5 : Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ s => ∃ k, Judges Δ k s))
    (u : Probes.Comparison.Units (Γ.lock .flat)) (bnd : Probes.Descent.checks u)
    (ha : Judges (Γ.lock .flat) a TT.cat) (hb : Judges (Γ.lock .flat) b TT.cat) :
    ∃ k, Judges Γ k (result a b) := by
  obtain ⟨_,hc⟩ := Probes.Descent.locality a6 u bnd
  exact boxed hc a4 a5 a6 ha hb

end RSTT.FlatParameters.Derivation.NamedArrows
