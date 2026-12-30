import FlatParameters.Glue36Pair

/-! Split the base point with a motive in the small universe. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

namespace Open

def branch := lam x (atPoint x a w)
def here := pair base u (free 4)
def branchType := all x fun y => all I fun j => app motive (pair base y j)
def node := fun k => Expr.two .split (input k) (branch k)

variable (Γ : Env) (n : Nat)

theorem branchReady : Judges (context Γ n) (branch 3) (branchType 3) := by
  have b := ((baseSorted Γ n).wk (x 3)).wk (I 4)
  have p : Judges ((point Γ n).bind (I 4)) (here 5) (base 5) :=
    .pack b ((uReady Γ n).wk (I 4)) .here
  have m := ((motiveReady Γ n).wk (x 3)).wk (I 4)
  have q := Judges.pi (Judges.basic .interval) (m.app p)
  have v : Conv (range I lo hi curve introLine 4) (all I (fun j => app motive (pair base u j)) 4) :=
    ((conversion _ _ 95).get (by decide +kernel)).down
  exact .lam (xReady Γ n) ((pairReady Γ n).conv q v)

theorem mapTyped : Judges (context Γ n) (glue x a w 3) (familyMap base a target 3) := by
  have z : Judges (total Γ n) (input 4) (base 4) := .here
  have h : Judges (total Γ n) (node 4) (app motive input 4) :=
    .split z ((motiveReady Γ n).wk (base 3)) ((branchReady Γ n).wk (base 3))
  exact .lam (baseSorted Γ n) (h.conv (resultReady Γ n) .beta)

end Open

theorem gluingTyped (Γ : Env) (n : Nat) : Judges Γ (gluing n 0) (gluingRule n 0) :=
  .lam (.typeU n) (.lam (Open.familyReady Γ n) (.lam (Open.linesReady Γ n) (Open.mapTyped Γ n)))

end RSTT.FlatParameters.Derivation.Glue36
