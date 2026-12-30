import FlatParameters.RhoPointFirst

/-! Compute the domain of insertion at the two outgoing faces. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Outer.Ordinary

namespace Seam

open Squares (X A stage)
open Pullback.Standard (frame res)
open Literal (H Δ)

namespace Reinsert
open Pullback.Standard (displayed displayedTotal forget forgetEdge)

def w := boundary H
def c := choices w
def values := reassemble w
def packet := Action.preimage c forget res values (triangle H)
theorem packetBeta : Conv (fiber 6) (packet 6) :=
  ((conversion _ _ 100).get (by decide +kernel)).down

namespace At
open Pullback.Standard.Variables (d x a checkAfter)
def linkAt := Context.link d.b x a (face d x a z)
theorem cTyped0 (Γ : Env) : Judges (Δ Γ 0) (c 6) (.univ 0) :=
  checkAfter (u:=linkAt 11) (t:=.univ 0) (point 0) (initial0 Γ) (by decide +kernel)
theorem cTyped1 (Γ : Env) : Judges (Δ Γ 1) (c 6) (.univ 1) :=
  checkAfter (u:=linkAt 11) (t:=.univ 1) (point 1) (initial1 Γ) (by decide +kernel)
end At
variable (Γ : Env) (n : Nat)
theorem packetTyped
    (b : Judges (stage Γ n) (Pullback.Standard.base 5) (.univ n))
    (f : Judges (stage Γ n) (forget 5) ((displayedTotal 5).fn (Pullback.Standard.base 5)))
    (r : Judges (stage Γ n) (res 5) (arr Family.triangles Pullback.Standard.base 5))
    (m : Judges (stage Γ n) (make 5) (makeType 5))
    (h : Judges (Δ Γ n) (w 6) (horns 6))
    (j : Judges (Δ Γ n) (c 6) (.univ n)) :
    Judges (Δ Γ n) (packet 6) (.univ n) := by
  let t := Literal.source 5
  have u := (m.wk t).app h
  have y := ((f.wkFn t).wkFn (c 6)).applyFn ((u.wk (c 6)).app Judges.here)
  have z := ((r.wk t).app (projectedTyped Γ n)).wk (c 6)
  have g := Judges.sigma j (Judges.ident ((b.wk t).wk (c 6)) y z)
  simp only [Nat.max_self] at g
  exact g
theorem packetTyped0 : Judges (Δ Γ 0) (packet 6) (.univ 0) :=
  packetTyped Γ 0 (Pullback.Standard.Variables.baseTyped0 Γ)
    (Display.fstTyped (Pullback.Standard.Variables.baseTyped0 Γ)
      (Pullback.Standard.Variables.displayTyped0 Γ))
    (Pullback.Standard.Variables.resTyped0 Γ) (typed0 Γ) (Open.boundaryTyped0 Γ) (At.cTyped0 Γ)
theorem leftTyped0 : Judges (Δ Γ 0) (elt (Joint.fromTotal 0) 6) (packet 6) := by
  have t : Judges (Δ Γ 0) (Joint.fromTotal 0 6) (Joint.family 0 6) := by
    refine At.cast (Joint.fromTotalTyped0.closed 0 _) ?_ ?_ <;> decide +kernel
  exact (At.specialize0 Γ (Joint.fromTotal 0) t).conv (packetTyped0 Γ) packetBeta
theorem rightTyped0 : Judges (Δ Γ 0) (elt (Joint.fromSections 0) 6) (packet 6) := by
  have t : Judges (Δ Γ 0) (Joint.fromSections 0 6) (Joint.family 0 6) := by
    refine At.cast (Joint.fromSectionsTyped0.closed 0 _) ?_ ?_ <;> decide +kernel
  exact (At.specialize0 Γ (Joint.fromSections 0) t).conv (packetTyped0 Γ) packetBeta
theorem packetTyped1 : Judges (Δ Γ 1) (packet 6) (.univ 1) :=
  packetTyped Γ 1 (Pullback.Standard.Variables.baseTyped1 Γ)
    (Display.fstTyped (Pullback.Standard.Variables.baseTyped1 Γ)
      (Pullback.Standard.Variables.displayTyped1 Γ))
    (Pullback.Standard.Variables.resTyped1 Γ) (typed1 Γ) (Open.boundaryTyped1 Γ) (At.cTyped1 Γ)
theorem leftTyped1 : Judges (Δ Γ 1) (elt (Joint.fromTotal 1) 6) (packet 6) := by
  have t : Judges (Δ Γ 1) (Joint.fromTotal 1 6) (Joint.family 1 6) := by
    refine At.cast (Joint.fromTotalTyped1.closed 0 _) ?_ ?_ <;> decide +kernel
  exact (At.specialize1 Γ (Joint.fromTotal 1) t).conv (packetTyped1 Γ) packetBeta
theorem rightTyped1 : Judges (Δ Γ 1) (elt (Joint.fromSections 1) 6) (packet 6) := by
  have t : Judges (Δ Γ 1) (Joint.fromSections 1 6) (Joint.family 1 6) := by
    refine At.cast (Joint.fromSectionsTyped1.closed 0 _) ?_ ?_ <;> decide +kernel
  exact (At.specialize1 Γ (Joint.fromSections 1) t).conv (packetTyped1 Γ) packetBeta
end Reinsert
end Seam
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
