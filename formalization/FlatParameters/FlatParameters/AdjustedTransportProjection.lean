import FlatParameters.AdjustedTransportNormal
import FlatParameters.TriangleAssemblyReduction

/-! The first projection of the gluing map at an actual pair forgets
its seam witness before the transport expression is normalized. -/
namespace RSTT.FlatParameters.Derivation.AdjustedTransport.Projection
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (Product)
open Transpose (add)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

def pick (x a w z t v : Expr) :=
  Expr.one .fst (evaluate (Glue36.Applied.map (Glue36.Applied.args x a w)) (.pack (Product x) z t) v)
def move := two (Glue36.shift (free 0) (free 1) (free 2) (free 3)) (free 4) (free 5)
def assign (x a w z t v : Expr) :=
  add (add (add (Glue36.Applied.args x a w) z) t) v
def result (x a w z t v : Expr) := sub (assign x a w z t v) (move 6)

theorem raw : Conv (pick (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)) (move 6) :=
  .trans (.one (.two .beta (.refl _))) (.trans (.one (.two .split (.refl _)))
    (.trans (.one (.two (.two .beta (.refl _)) (.refl _)))
      (.trans (.one (.two .beta (.refl _))) (.trans (.one .beta) .fst))))

theorem sub_pick (s : Sub) (x a w z t v : Expr) :
    sub s (pick x a w z t v) =
      pick (sub s x) (sub s a) (sub s w) (sub s z) (sub s t) (sub s v) := by
  simp only [pick,evaluate,sub,RelativeGluing.sub_Product,Glue36.Applied.map,Diagram38.sub_args]

theorem apply (x a w z t v : Expr) : Conv (pick x a w z t v) (result x a w z t v) := by
  have p := raw.subst (assign x a w z t v)
  rw [sub_pick] at p
  exact p
end RSTT.FlatParameters.Derivation.AdjustedTransport.Projection
