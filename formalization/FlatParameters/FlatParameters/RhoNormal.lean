import FlatParameters.RhoBase

/-! The insertion computes on the canonical pair, including its reflexive path. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

def scope (n : Nat) := Scope.empty.bind (insertType n).read
def shape (n : Nat) := normal n (free 0) 1

theorem instantiate {a x t : Expr} {i : Nat} (e : Every (Env.empty.bind a) t (.univ i))
    (h : Every .empty x a) : Every .empty (Expr.subst 0 x t) (.univ i) := by
  intro j Δ r
  rw [shift_subst]
  exact (e (Rises.snoc r a)).inst (h r)

theorem openType0 : Every (scope 0).env (shape 0).raw (level 0).read :=
  ((check (search 90) (scope 0) (shape 0) (level 0).read).get (by decide +kernel)).down
theorem normalTyped0 : Every .empty (normalAt 0).read (level 0).read :=
  instantiate (i:=1) openType0 insertChecked0
theorem openType1 : Every (scope 1).env (shape 1).raw (level 1).read :=
  ((check (search 90) (scope 1) (shape 1) (level 1).read).get (by decide +kernel)).down
theorem normalTyped1 : Every .empty (normalAt 1).read (level 1).read :=
  instantiate (i:=2) openType1 insertChecked1

end RSTT.FlatParameters.Derivation.Promotion.Rho
