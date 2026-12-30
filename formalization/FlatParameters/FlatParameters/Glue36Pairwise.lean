import FlatParameters.Glue36PairwiseFormation

/-! Compute the split defining the gluing map, then pass from paired lines to arbitrary lines. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

open Promotion.DiagramTest (P pTyped)
namespace Open
def evaluation (v k : Form) := lam I fun j =>
  app (glue x a w) (pair base (app v j) (app k j))
def separate := all (arr I x) fun v => all (arr I I) fun k =>
  let input := row x a v k
  let output := row x target v k
  GlueLift.preserves I input (evaluation v k) (app P input) (app P output)
def pairwiseOp (n : Nat) := evaluate (evaluate (evaluate (Lines.test n) (I 0) (P 0))
    (x 3) (a 3)) (target 3) (glue x a w 3)

theorem onPair : Conv (evaluation ShiftTest.v ShiftTest.k 8)
    (pairMap x a w ShiftTest.v ShiftTest.k 8) :=
  .bind (.refl _) (.trans .beta (.trans .split (.two .beta (.refl _))))
theorem compute : Conv (separate 3) (pairwise x a w 3) :=
  .bind (.refl _) (.bind (.refl _) (.bind (.refl _) (.bind (.refl _)
    (.two (.refl _) (.bind (.refl _) (.two (.two onPair (.refl _)) (.refl _)))))))
theorem separateTyped (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1) :
    Judges (context Γ n) (pairwiseOp n) (arr separate full 3) := by
  have d := ((Lines.testTyped (context Γ n) n hn).app (.basic .interval)).app (pTyped _)
  have k := ((d.app (xReady Γ n)).app (aReady Γ n)).app (targetReady Γ n)
  exact k.app (mapTyped Γ n)
theorem pairwiseTyped (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1) :
    Judges (context Γ n) (pairwiseOp n)
      (arr (pairwise x a w) (GlueLift.markMap I P base a (bundle x a w) (glue x a w)) 3) :=
  (separateTyped Γ n hn).conv ((ShiftTest.pairsSort Γ n).fn (fullSort Γ n hn))
    (.bind compute (.refl _))
end Open

end RSTT.FlatParameters.Derivation.Glue36
