import FlatParameters.CategoryTests

/-! Conversion from a record of four predicates to the original closed
classifier syntax. Both transpositions on the inner test are used. -/
namespace RSTT.FlatParameters.Categories
open TT Products Transpose
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

theorem evalRecord (y p q : Expr) :
    Conv (Display.eval (record y p q)) (pairOf (Display.eval p) (Display.eval q)) :=
  Ext.familyBeta _ _

theorem evalPredicate {p r : Expr} (y : Expr) (e : Conv (Display.eval p) r) :
    Conv (Display.eval (predicate y p)) (transpose y r) :=
  (Ext.familyBeta _ _).trans (Space.transposeCongr _ _ (e.ren (up Nat.succ)))

theorem evalLines : Conv (Display.eval onLines) (transpose U TT.localTest) :=
  evalPredicate U (p:=lifts) (Ext.familyBeta _ _)

theorem evalSquares : Conv (Display.eval onSquares) (transpose U TT.arrowTest) :=
  evalPredicate U (p:=predicate U.power square)
    (evalPredicate U.power (p:=square) (r:=TT.squareTest) (Ext.familyBeta _ _))

theorem fieldConversion : Conv (Display.eval fields) raw :=
  (evalRecord _ _ _).trans (pairCongr (Ext.familyBeta _ _)
    ((evalRecord _ _ _).trans (pairCongr (Ext.familyBeta _ _)
      ((evalRecord _ _ _).trans (pairCongr evalSquares evalLines)))))

theorem codeConversion : Conv (Display.total U fields) TT.cat := by
  rw [original]
  exact .bind (.refl _) fieldConversion

theorem projectConversion : Conv (Display.fst U fields) TT.objects :=
  .bind codeConversion (.refl _)

theorem categoryTyped (Γ : Env) : Judges Γ TT.cat (.univ 1) := closed TT.cat_typed Γ
theorem objectsTyped (Γ : Env) : Judges Γ TT.objects (TT.cat.fn U) :=
  closed TT.objects_typed Γ

end RSTT.FlatParameters.Categories
