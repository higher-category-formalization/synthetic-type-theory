import FlatParameters.NamedSpace
import FlatParameters.Diagram38Change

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

def W := Diagram38.target X
def src (r : Expr) := Expr.one .fst (.one .snd r)
def dst (r : Expr) := Expr.one .fst (.one .snd (.one .snd r))
def adjust (r : Expr) :=
  let t := Expr.one .fst r
  move X (Diagram38.source X t) (dest X t)
    (D (.one .fst (src r))) (D (.one .fst (dst r)))
    (arrow X t) (.one .snd (src r)) (.one .snd (dst r))
def unpack (r : Expr) := mk (atTarget X r) (adjust r)
def back := Expr.bind .lam W (unpack (.var 0))

theorem wTyped (Γ : Env) : Judges Γ W (.univ 1) := Diagram38.targetTyped (xTyped Γ)
theorem sub_unpack (s : Sub) (r : Expr) : sub s (unpack r) = unpack (sub s r) := by
  simp only [unpack,sub_mk,Diagram38.Fibers.sub_atTarget,adjust,sub_move,Diagram38.sub_source,
    Diagram38.sub_dest,Diagram38.sub_arrow,sub_D,src,dst,sub,constSub _ (xTyped .empty)]
theorem backBeta (r : Expr) : Conv (.two .app back r) (unpack r) := by
  apply Conv.trans .beta
  rw [← sub_replace,sub_unpack]; exact .refl _
theorem mCongr {u' v' : Expr} (p : Conv u u') (q : Conv v v') : Conv (M u v) (M u' v') :=
  .bind (.refl _) (.bind (.two (convWk (.two (.refl _) p)) (.refl _))
    (convWk (.two (convWk (.two (.refl _) q)) (.refl _))))
theorem unpackTyped (hr : Judges Γ r W) : Judges Γ (unpack r) V := by
  have t := recordOf hr
  have x := xTyped Γ
  have l := (dataOf hr).fst
  have f := (Categories.tailTyped (dataOf hr)).fst
  have b := targetEnds x hr
  have h := moveTyped x (Diagram38.sourceTyped x t) (destTyped x t)
    (dTyped l.fst) (dTyped f.fst) (arrowTyped x t) (pathOfFiber l) (pathOfFiber f)
  exact mkTyped b (h.conv (pointTyped b) (mCongr .fst .snd).symm)
theorem backTyped (Γ : Env) : Judges Γ back (W.fn V) := by
  have t := Judges.here (Γ:=Γ) (a:=W)
  rw [Expr.closed_wk _ 0 (wTyped .empty).scope] at t
  rw [Expr.fn,Expr.closed_wk _ 0 (vTyped .empty).scope]
  exact .lam (wTyped Γ) (unpackTyped t)

end RSTT.FlatParameters.Derivation.NamedArrows
