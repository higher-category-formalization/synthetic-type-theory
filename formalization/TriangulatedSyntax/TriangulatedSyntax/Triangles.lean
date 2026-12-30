import TriangulatedSyntax.Fibers
import TriangulatedSyntax.Gluing

/-! Both homotopies of the modal transposition. The left law is presented
as a path with endpoints computing to the two expected composites. -/
namespace RSTT.TT

variable {a b : Expr} {i j : Nat}
local notation "F" => forward a b
local notation "D" => src a b
local notation "R" => dst a b
local notation "P" => Expr.two Binary.tiny a b
local notation "x" => Expr.var 0

theorem rightTriangle (ha : Has [] a (.univ i)) (hb : Has [] b (.univ j)) :
    Has [R] (counitPath P x) (.two .ident (.two .app F (inverseTerm P x)) x) :=
  rightLaw (source ha hb) (act ha hb) (tiny_inv ha hb)
    (show Has [R] x R from .var (by rw [lookup,Expr.constant_wk (target ha hb).scope]))

theorem leftTriangle (ha : Has [] a (.univ i)) (hb : Has [] b (.univ j)) :
    Has [D] (leftPath D F P x) (.two .ident
      (.two .app (project D F x) (chosen P (.two .app F x)))
      (.two .app (project D F x) (canonical D F x))) :=
  leftLaw (source ha hb) (target ha hb) (act ha hb) (tiny_inv ha hb)

theorem startLeft : Red (.two .app (project D F x) (chosen P (.two .app F x)))
    (inverseTerm P (.two .app F x)) :=
  .beta

theorem endLeft : Red (.two .app (project D F x) (canonical D F x)) x :=
  .trans .beta .fst

end RSTT.TT
