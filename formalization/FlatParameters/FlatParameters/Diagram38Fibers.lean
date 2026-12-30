import FlatParameters.Diagram38FibersSquare
import FlatParameters.Diagram38Equivalence

/-! Restriction of the flat diagram equivalence to two prescribed endpoints. -/
namespace RSTT.FlatParameters.Derivation.Diagram38.Fibers
open TT
open LICS.Mode
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

open RelativeGluing (Product sub_Product productTyped)
variable {Γ : Env} {x d r u v : Expr}

def lines (x u v : Expr) := fiber (input x) (p x) (pair x u v)
def arrows (x u v : Expr) := fiber (target x) (q x) (pair x u v)
def atPair (x t y : Expr) := comparison 1 1 1 (input x) (target x) (ends x)
  (p x) (q x) (map x) t (constantPath x) y

theorem sub_lines (s : Sub) (x u v : Expr) :
    sub s (lines x u v) = lines (sub s x) (sub s u) (sub s v) := by
  rw [lines,sub_fiber,sub_input,sub_p,sub_pair]; rfl
theorem sub_arrows (s : Sub) (x u v : Expr) :
    sub s (arrows x u v) = arrows (sub s x) (sub s u) (sub s v) := by
  rw [arrows,sub_fiber,sub_target,sub_q,sub_pair]; rfl

theorem linesTyped (hx : Judges Γ x (.univ 1)) (hu : Judges Γ u (x.fn TT.cat))
    (hv : Judges Γ v (x.fn TT.cat)) : Judges Γ (lines x u v) (.univ 1) :=
  fiberTyped (inputTyped hx) (endsTyped hx) (pTyped hx) (pairTyped hx hu hv)
theorem arrowsTyped (hx : Judges Γ x (.univ 1)) (hu : Judges Γ u (x.fn TT.cat))
    (hv : Judges Γ v (x.fn TT.cat)) : Judges Γ (arrows x u v) (.univ 1) :=
  fiberTyped (targetTyped hx) (endsTyped hx) (qTyped hx) (pairTyped hx hu hv)

theorem restrict {t y : Expr} (hx : Judges (Γ.lock flat) x (.univ 1))
    (ht : Judges Γ t (Reverse.conclusion x)) (hy : Judges (Γ.lock flat) y (ends x)) :
    Judges Γ (atPair x t y) (equivType (.one .flat (fiber (input x) (p x) y))
      (.one .flat (fiber (target x) (q x) y))) :=
  boxed (inputTyped hx) (targetTyped hx) (endsTyped hx) (pTyped hx) (qTyped hx)
    (mapTyped hx) (commutes hx) ht hy

theorem atEnds {t : Expr} (hx : Judges (Γ.lock flat) x (.univ 1))
    (ht : Judges Γ t (Reverse.conclusion x)) (hu : Judges (Γ.lock flat) u (x.fn TT.cat))
    (hv : Judges (Γ.lock flat) v (x.fn TT.cat)) :
    Judges Γ (atPair x t (pair x u v))
      (equivType (.one .flat (lines x u v)) (.one .flat (arrows x u v))) :=
  restrict hx ht (pairTyped hx hu hv)
end RSTT.FlatParameters.Derivation.Diagram38.Fibers
