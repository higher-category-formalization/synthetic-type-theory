import FlatParameters.PowerAction

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace PowerSplit
open Transpose TotalContraction


def actOnLines (x a b f : Expr) := projection x.power (lines x a) (lines x b) (send x a f)
def first (x a b f z : Expr) := twice (actOnLines x a b f) (comparison x a) z
def second (x a b f z : Expr) :=
  twice (comparison x b) (powMap (Display.total x a) (projection x a b f)) z

theorem beta : Conv (first (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
    (second (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)) :=
  ((conversion _ _ 60).get (by decide +kernel)).down

theorem atTerms (x a b f z : Expr) : Conv (first x a b f z) (second x a b f z) := by
  let r := add (add (add (add (add Expr.var x) a) b) f) z
  have q := beta.subst r
  simp only [first,second,twice,actOnLines,sub,sub_projection,sub_comparison,sub_send,sub_powMap,
    sub_lines,Display.sub_total,Expr.power,sub_fn] at q
  exact q

theorem square (x a b f : Expr) :
    PowerTransfer.Strict (powMap (Display.total x a) (projection x a b f)) (actOnLines x a b f)
      (comparison x a) (comparison x b) := by
  intro s z
  simp only [actOnLines,sub_projection,sub_comparison,sub_send,sub_powMap,
    sub_lines,Display.sub_total,Expr.power,sub_fn,sub]
  exact atTerms _ _ _ _ _

end PowerSplit
end RSTT.FlatParameters.Derivation
