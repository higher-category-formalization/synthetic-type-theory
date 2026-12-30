import FlatParameters.VerticalCompute

/-! Supply the interval, the two tests on the target, and the morphism of classified families. -/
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
def args (x f g h a c : Expr) : Sub :=
  let t := add (add (add (add (fun _ => .univ 0) extOp) (I 0)) (lo 0)) (hi 0)
  let u := add (add (add (add t (P 0)) Realization.segalCode) Categories.rezk) Categories.lifts
  let v := add (add u (GlueLift.unpack 0)) Stationary.result
  add (add (add (add (add (add v x) f) g) h) a) c

theorem atCoherent (x f g h a c : Expr) :
    sub (args x f g h a c) (atLines Open.i Open.base Open.l Open.gl 16) =
    Categories.coherent (Product x) (Glue x f g h) := by
  have r : sub (args x f g h a c) (atLines Open.i Open.base Open.l Open.gl 16) =
      sub (MarkedRows.feeds Categories.lifts a x f g h a c a) (MarkedRows.Variables.conclusion 13) := by
    rfl
  rw [r,MarkedRows.conclusionSub _ (fun s => constSub s (Categories.liftsTyped .empty)),
    MarkedRows.coherentEq]
  simp only [Categories.coherent,Transpose.tested,Display.sub_sections,Transpose.sub_cubes,
    Transpose.sub_act,RelativeGluing.sub_Product,RelativeGluing.sub_Glue,sub,
    constSub _ (Categories.liftsTyped .empty)]
  rfl

def condition := conditions Open.i Open.b Open.x Open.f Open.g Open.h Open.m 17
theorem atPreserves (x f g h a c w : Expr) :
    sub (add (args x f g h a c) w) condition =
    GlueLift.Preserves (Product x) (Glue x f g h) (MarkedRows.pulled x g) (MarkedRows.project x f g h) := by
  rw [← MarkedRows.projEq a x f g h a c a w]
  rfl

end RSTT.FlatParameters.Derivation.VerticalTransport
