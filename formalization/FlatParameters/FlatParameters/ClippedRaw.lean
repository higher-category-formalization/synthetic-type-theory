import FlatParameters.Elimination

/-! A descending simplex using only the interval, binary meet,
identity and dependent sums. Its nullary end is the reflexive
path type at the lower endpoint. -/
namespace RSTT.FlatParameters.Probes.Clipped
open TT

def sectionType : Nat → Expr → Expr
| 0, _ => .two .ident (.basic .lo) (.basic .lo)
| n+1, u => .bind .sigma (.basic .interval)
    (.bind .sigma (sectionType n (.var 0))
      ((Expr.two .ident (evaluate (.basic .meet) (.var 0) (u.wk 0)) (.var 0)).wk 0))

def shape (n : Nat) := sectionType n (.basic .hi)

end RSTT.FlatParameters.Probes.Clipped
