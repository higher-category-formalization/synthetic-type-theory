import TriangulatedSyntax.Local
import TriangulatedSyntax.Witness

/-! Closed classifier expressions. No classifier declarations occur in
the signature. The forgetful families are the first projections. -/
namespace RSTT.TT
open Form

abbrev base := Expr.univ 0
def localTest := hasLocal (free 0) 1
def squareTest := innerAt (free 0) 1
def arrowTest := transpose base.power squareTest
def catTest := Expr.bind .sigma (simplicial (free 0) 1)
  (.bind .sigma (rezk (free 0) 2)
    (.bind .sigma (atIndex base arrowTest 2) (atIndex base localTest 3)))
def cat := Expr.bind .sigma base catTest
def objects := Expr.bind .lam cat (.one .fst (.var 0))

set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

theorem localDef : Has [base.power] localTest (.univ 0) := checked 90 rfl

theorem innerDef : Has [base.power.power] squareTest (.univ 0) := checked 80 rfl

theorem innerOne : Has [base.power] arrowTest (.univ 1) :=
  transpose_typed (Has.typeU 0 (g:=[])).power innerDef

theorem localLifts_typed :
    Has [base] (transpose base localTest) (.univ 1) :=
  transpose_typed (.typeU 0) localDef

theorem innerLifts_typed :
    Has [base] (transpose base arrowTest) (.univ 1) :=
  transpose_typed (.typeU 0) innerOne

theorem simDef : Has [base] (simplicial (free 0) 1) (.univ 0) := checked 65 rfl

theorem rezkDef :
    Has [simplicial (free 0) 1,base] (rezk (free 0) 2) (.univ 0) := checked 110 rfl

theorem cat_typed : Has [] cat (.univ 1) := by
  refine Has.sigma (i:=1) (j:=1) (.typeU 0) ?_
  refine Has.sigma (i:=0) (j:=1) simDef ?_
  refine Has.sigma (i:=0) (j:=1) rezkDef ?_
  refine Has.sigma (i:=1) (j:=1) ?_ ?_
  · exact name_typed (.typeU 0) innerOne (k:=2) (by intro r; exact .var rfl)
  · exact name_typed (.typeU 0) localDef (k:=3) (by intro r; exact .var rfl)

theorem objects_typed : Has [] objects (Expr.fn cat base) := by
  have v : Has [cat] (.var 0) cat :=
    .var (by rw [lookup,Expr.constant_wk cat_typed.scope])
  exact .lam cat_typed (.fst v)

end RSTT.TT
