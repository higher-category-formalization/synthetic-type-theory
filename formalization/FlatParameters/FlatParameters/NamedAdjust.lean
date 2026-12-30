import FlatParameters.NamedRight

namespace RSTT.FlatParameters.Derivation.NamedArrows
open TT
set_option maxRecDepth 35000
set_option maxHeartbeats 5900000
set_option pp.maxSteps 1000

open Diagram38.Interval (X xTyped)
open Diagram38.Fibers (ends endsTyped pair pairTyped q qTyped qBeta atTarget targetEnds)
open RelativeGluing (Map sub_Map)
open Diagram38 (RTyped R source dest arrow)
variable {Γ : Env} {u v z w h r e a b : Expr}
open Diagram38.Change (move moveTyped moveRefl moveCongr sub_move recordPath)
open Diagram38 (targetTyped recordOf dataOf sourceTyped destTyped arrowTyped)

theorem Issued.adjusts (k : Issued r u v h) :
    Conv (adjust r) (.bind .lam X (Display.eval h)) := by
  have c : Conv (Display.eval (.one .fst r)) (Display.eval (triple u v h)) :=
    .two (convWk k.edge) (.refl _)
  have f : Conv (Diagram38.source X (.one .fst r)) (D u) :=
    .trans (.bind (.refl _) (.one c)) (srcBeta u v h)
  have g : Conv (dest X (.one .fst r)) (D v) :=
    .trans (.bind (.refl _) (.one (.one c))) (dstBeta u v h)
  have t : Conv (arrow X (.one .fst r)) (.bind .lam X (Display.eval h)) :=
    .trans (.bind (.refl _) (.one (.one c))) (arrBeta u v h)
  exact .trans (moveCongr (.refl X) f g (.two (.refl _) k.left) (.two (.refl _) k.right)
    t k.first k.last) (moveRefl _ _ _ _)

def expanded (z : Expr) := repack (ends X) z
def expand (w : Expr) := mk (expanded (.one .fst w)) (.bind .lam X (Display.eval (.one .snd w)))
theorem rewrites {f : Expr} (k : Reads f) (w : Expr) :
    Conv (twice back f w) (expand w) :=
  let c := k w
  .trans (backBeta _) (.pack (.refl _) (.pack (.refl _) c.left c.right) c.adjusts)

theorem sub_expanded (s : Sub) (z : Expr) : sub s (expanded z) = expanded (sub s z) := by
  simp only [expanded,repack,sub,constSub _ (endsTyped (xTyped .empty))]
theorem sub_point (s : Sub) (z : Expr) : sub s (point z) = point (sub s z) := by
  rw [point,sub_M,sub,sub]; rfl
theorem expandedTyped (hz : Judges Γ z (ends X)) : Judges Γ (expanded z) (ends X) :=
  repackTyped (endsTyped (xTyped Γ)) hz

theorem reassemble (hz : Judges Γ z (ends X)) (hh : Judges Γ h (point z)) :
    Judges Γ (mk (expanded z) h) V :=
  mkTyped (expandedTyped hz) (hh.conv (pointTyped (expandedTyped hz)) (mCongr .fst .snd).symm)

def insert (z : Expr) := Expr.bind .lam (point z) (mk (expanded (z.wk 0)) (.var 0))
theorem insertTyped (hz : Judges Γ z (ends X)) : Judges Γ (insert z) ((point z).fn V) := by
  have b := hz.wk (point z)
  rw [Expr.closed_wk _ 0 (endsTyped (xTyped .empty)).scope] at b
  have m := Judges.here (Γ:=Γ) (a:=point z)
  rw [wk_subst,sub_point,← wk_subst] at m
  rw [Expr.fn,Expr.closed_wk _ 0 (vTyped .empty).scope]
  exact .lam (pointTyped hz) (reassemble b m)
theorem insertBeta (z h : Expr) :
    Conv (.two .app (insert z) h) (mk (expanded z) h) := by
  apply Conv.trans .beta
  rw [← sub_replace,sub_mk,sub_expanded,sub_replace,Expr.sub_wk]
  exact .refl _

end RSTT.FlatParameters.Derivation.NamedArrows
