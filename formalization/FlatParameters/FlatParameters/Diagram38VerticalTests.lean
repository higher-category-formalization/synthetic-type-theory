import FlatParameters.Diagram38SameName
import FlatParameters.Diagram38Glue

/-! Recover the four tests from the decoding path of an arbitrary name in an ordinary context. -/
namespace RSTT.FlatParameters.Derivation.Diagram38
open TT
open RelativeGluing (Product Map Glue sub_Map sub_Product sub_Glue productTyped)
open GlueLift (Preserves)
open Glue36
open Glue36.Applied (args)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000


def assignTests (x : Expr) := Categories.four (x.wk 0) (.var 0)

theorem assignTestsTyped {Γ : Env} {x : Expr} (hx : Judges Γ x (.univ 1)) :
    Judges (Γ.bind (x.fn (.univ 0))) (assignTests x) (.univ 1) := by
  have t := Judges.here (Γ:=Γ) (a:=x.fn (.univ 0))
  rw [wk_fn] at t
  exact Categories.fourTyped (hx.wk _) t
theorem testsAt (x a : Expr) : Expr.subst 0 a (assignTests x) = Categories.four x a := by
  rw [assignTests,← sub_replace,SmallNames.sub_four,sub_replace,Expr.sub_wk]
  rfl

theorem testsOfName {Γ : Env} {x a n : Expr} (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a (x.fn (.univ 0))) (hn : Judges Γ n (Categories.names x a)) :
    ∃ t, Judges Γ t (Categories.four x a) := by
  have d := (hx.post (Categories.categoryTyped _) (Categories.objectsTyped _)).applyFn hn.fst
  have k := (SmallNames.sendTyped (Categories.categoryTyped Γ) hx hn.fst
    (Categories.objectsTyped Γ) (Categories.decoder Γ)).conv
    (Categories.fourTyped hx d) (fourCongr _ (.symm (postBeta _ _ _ _)))
  have p := Judges.transport (d:=SmallNames.send x (.one .fst n) TT.objects Categories.decodeConditions)
    (hx.fn (.typeU 0)) d (assignTestsTyped hx) (by rw [testsAt]; exact k) ha (pathOfFiber hn)
  rw [testsAt] at p
  exact ⟨_,p⟩
end RSTT.FlatParameters.Derivation.Diagram38
