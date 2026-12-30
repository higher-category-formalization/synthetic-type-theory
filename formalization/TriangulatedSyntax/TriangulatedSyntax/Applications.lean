import TriangulatedSyntax.Total
import TriangulatedSyntax.Classifier

namespace RSTT.TT

theorem totalCat :
    Has [] (program cat groth) (signature cat (.univ 0)) :=
  total_typed (p:=catTest) cat_typed

theorem projectCat :
    Has [] (program cat projection) (signature cat (Expr.fn groth (.var 1))) :=
  forget_typed (p:=catTest) cat_typed

theorem totalSpace :
    Has [] (program (spaces 0) groth) (signature (spaces 0) (.univ 0)) :=
  total_typed (p:=amazing (Form.U 0) covLift (Form.free 0) 1) spaces_typed

theorem projectSpace :
    Has [] (program (spaces 0) projection) (signature (spaces 0) (Expr.fn groth (.var 1))) :=
  forget_typed (p:=amazing (Form.U 0) covLift (Form.free 0) 1) spaces_typed

end RSTT.TT
