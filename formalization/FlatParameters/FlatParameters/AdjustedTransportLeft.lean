import FlatParameters.AdjustedTransportNormal
import FlatParameters.TriangleAssemblyReduction
import FlatParameters.RhoSpine

namespace RSTT.FlatParameters.Derivation.AdjustedTransport.Normal
open TT
set_option maxRecDepth 35000
set_option maxHeartbeats 8000000
set_option pp.maxSteps 3000



open Promotion.Rho.Outer.Ordinary.Seam.Reinsert.Square

open TT.Form TT.Induction Disjunction
open TriangleAssembly (bottom choicesOver diagonal)
open Triangle39 (shift move shiftBeta coordinates grid point gridBeta pull)
def pos (n : Nat) := Expr.pack (RelativeGluing.Product (X n)) (Z n) (T n)
def dom (n : Nat) := Expr.two .app (bottom (X n) (A n) (choicesOver (X n) (W n))) (pos n)
def vertex (n : Nat) := Expr.two .app (A n) (Triangle39.point (X n) (Z n) (coordinates (T n) (.basic .lo)))
def throughAt (n : Nat) :=
  evaluate (diagonal (X n) (A n) (choicesOver (X n) (W n))) (pos n) (.var 0)
def throughAction := two action (app r T) (free 5)
def via (n : Nat) := Expr.two .app (.one .fst
  (evaluate (W n) (.bind .lam (.basic .interval)
    (Triangle39.point (X (n+1)) (Z (n+1)) (coordinates (T (n+1)) (.var 0)))) (.var 0))) (.basic .hi)
theorem rBeta (i j : Expr) : Conv (evaluate (r 0) i j) (coordinates i j) := by
  have c : Conv (.two .app (r 0) i) (Triangle39.straight i) := by
    refine .trans .beta ?_
    change Conv (Expr.subst 0 i (Triangle39.straight (.var 0))) _
    rw [← sub_replace,Triangle39.sub_straight]
    exact .refl _
  exact .trans (.two c (.refl _)) (Triangle39.straightBeta i j)
theorem sourceNormal : Conv (source 5) (dom 5) := by
  have l : Conv (source 5) (vertex 5) :=
    .trans .beta (.two (.refl _) (.pack (.refl _) (.refl _) (rBeta (T 5) (.basic .lo))))
  have u : Conv (dom 5) (vertex 5) :=
    .trans .beta ((Triangle39.pullBeta (X 5) (A 5) (Z 5) (T 5) (.basic .lo)).trans (.two (.refl _) (gridBeta (X 5) (Z 5) (T 5) (.basic .lo))))
  exact l.trans u.symm

theorem actionVia : Conv (throughAction 6) (via 6) :=
  ((Compute.run 56 _ _).get (by decide +kernel)).down
theorem diagonalVia : Conv (throughAt 6) (via 6) :=
  ((Compute.run 56 _ _).get (by decide +kernel)).down

def lhs := Motion.value TT.simplex family action hi (app r T) (app r hi) top (free 5)
def lowSide (n : Nat) := evaluate (Triangle39.shift (X n) (A n)) (pos n) (throughAt n)
theorem left : Conv (lhs 6) (lowSide 6) := by
  refine .trans ?_ (shiftBeta (X 6) (A 6) (Z 6) (T 6) (throughAt 6)).symm
  have e := rBeta (T 6) (.basic .hi)
  have h := actionVia.trans diagonalVia.symm
  have q := rBeta (.basic .hi) (.basic .hi)
  exact .two (.two (.two (.two (.two (.refl _) e) (.bind (.refl _)
    (.bind (.two (convWk e) (.refl _)) (.refl _)))) h) q) (.refl _)
end RSTT.FlatParameters.Derivation.AdjustedTransport.Normal
