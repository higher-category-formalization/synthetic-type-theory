import FlatParameters.VerticalData

/-! Instantiate the line comparison at an open morphism of families. -/
namespace RSTT.FlatParameters.Derivation.VerticalTransport
open TT TT.Form TT.Induction Disjunction
open GlueLift (atLines markMap mapType select pullBack)
open RelativeGluing (atEach graph product family glued)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000


open Transpose (add)
open RelativeGluing (Map Product Glue)
open GlueLift (Preserves)
variable {Γ : Env} {x f g h a c w p : Expr}

theorem assign (hx : Judges Γ x (.univ 1)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hg : Judges Γ g (x.fn (.univ 0))) (hh : Judges Γ h (Map x f g))
    (ha : Judges Γ a (Display.sections x Realization.segalCode g))
    (hc : Judges Γ c (Categories.pointRezk x g))
    (hw : Judges Γ w (Categories.coherent (Product x) (Glue x f g h)))
    (hp : Judges Γ p (Preserves (Product x) (Glue x f g h)
      (MarkedRows.pulled x g) (MarkedRows.project x f g h))) :
    SubOK Open.scope.env Γ (add (add (args x f g h a c) w) p) := by
  unfold Open.scope
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    change Judges Γ p (sub (add (args x f g h a c) w) condition)
    rw [atPreserves]
    exact hp)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    change Judges Γ w (sub (args x f g h a c) (atLines Open.i Open.base Open.l Open.gl 16))
    rw [atCoherent]
    exact hw)
  unfold args
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact hc)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact ha)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact hh)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact hg)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact hf)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact hx)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact stableTyped Γ)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact GlueLift.decodeTyped Γ)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Categories.liftsTyped Γ)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Categories.rezkTyped Γ)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Realization.codeTyped Γ)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Promotion.DiagramTest.pTyped Γ)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .hi)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .lo)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .interval)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact extReady.closed 0 Γ)
  intro i t ρ e
  cases e.1

end RSTT.FlatParameters.Derivation.VerticalTransport
