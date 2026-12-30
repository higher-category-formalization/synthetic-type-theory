import FlatParameters.NamedExpansion
import FlatParameters.Diagram38Fibers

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

def Y := X.fn TT.cat
def O := FlatParameters.post X TT.cat TT.objects
def D (u : Expr) := Expr.two .app O u
def M (u v : Expr) := Map X (D u) (D v)
def T := Expr.bind .lam Y (.bind .lam Y (M (.var 1) (.var 0)))
def rel := Expansion.rel Y T
def V := Display.total (ends X) rel
def point (z : Expr) := M (.one .fst z) (.one .snd z)
def mk (z h : Expr) := Expr.pack V z h

theorem yTyped (Γ : Env) : Judges Γ Y (.univ 1) :=
  (xTyped Γ).fn (Categories.categoryTyped Γ)
theorem oTyped (Γ : Env) : Judges Γ O (Y.fn (X.fn (.univ 0))) :=
  (xTyped Γ).post (Categories.categoryTyped Γ) (Categories.objectsTyped Γ)
theorem dTyped (hu : Judges Γ u Y) : Judges Γ (D u) (X.fn (.univ 0)) :=
  (oTyped Γ).applyFn hu
theorem mTyped (hu : Judges Γ u Y) (hv : Judges Γ v Y) : Judges Γ (M u v) (.univ 1) :=
  .pi (xTyped Γ) ((Display.evalTyped (dTyped hu)).fn (Display.evalTyped (dTyped hv)))
theorem tTyped (Γ : Env) : Judges Γ T (Expansion.ops Y) :=
  by
    have l := Judges.here (Γ:=Γ) (a:=Y)
    have r := Judges.here (Γ:=Γ.bind Y) (a:=Y)
    have b := Expr.closed_wk Y 0 (yTyped .empty).scope
    rw [b] at l r
    have j := l.wk Y
    rw [b] at j
    rw [Expansion.ops, Expr.fn,wk_fn,b]
    exact .lam (yTyped Γ) (.lam (yTyped _) (mTyped j r))
theorem relTyped (Γ : Env) : Judges Γ rel ((ends X).fn (.univ 1)) := by
  have p := Judges.here (Γ:=Γ) (a:=ends X)
  rw [Expr.closed_wk _ 0 (endsTyped (xTyped .empty)).scope] at p
  rw [rel, Expansion.rel, Expr.closed_wk _ 0 (tTyped .empty).scope]
  exact .lam (endsTyped (xTyped Γ)) (((tTyped _).applyFn p.fst).applyFn (Categories.tailTyped p))
theorem vTyped (Γ : Env) : Judges Γ V (.univ 1) :=
  Display.totalTyped (endsTyped (xTyped Γ)) (relTyped Γ)
theorem sub_D (s : Sub) (u : Expr) : sub s (D u) = D (sub s u) := by
  rw [D,sub,constSub _ (oTyped .empty)]; rfl
theorem sub_M (s : Sub) (u v : Expr) : sub s (M u v) = M (sub s u) (sub s v) := by
  rw [M,sub_Map,constSub _ (xTyped .empty),sub_D,sub_D]; rfl
theorem sub_mk (s : Sub) (z h : Expr) : sub s (mk z h) = mk (sub s z) (sub s h) := by
  rw [mk,sub,constSub _ (vTyped .empty)]; rfl
theorem relBeta (z : Expr) : Conv (.two .app rel z) (point z) := by
  apply Conv.trans .beta
  rw [Expr.closed_wk _ 0 (tTyped .empty).scope]
  change Conv (Expr.subst 0 z (evaluate T (.one .fst (.var 0)) (.one .snd (.var 0)))) _
  rw [← sub_replace,evaluate,sub,sub,sub,sub,constSub _ (tTyped .empty)]
  apply Conv.trans (.two .beta (.refl _))
  rw [← sub_replace,sub,constSub _ (yTyped .empty),sub_M]
  apply Conv.trans .beta
  rw [← sub_replace,sub_M]
  change Conv (M (sub (replaceAt 0 (.one .snd z)) ((Expr.one .fst z).wk 0)) (.one .snd z)) _
  rw [sub_replace,Expr.sub_wk]
  exact .refl _
theorem pointTyped (hz : Judges Γ z (ends X)) : Judges Γ (point z) (.univ 1) :=
  mTyped hz.fst (Categories.tailTyped hz)
theorem valueTyped (hw : Judges Γ w V) :
    Judges Γ (.one .snd w) (point (.one .fst w)) :=
  (Display.secondTyped hw).conv (pointTyped hw.fst) (relBeta _)
theorem mkTyped (hz : Judges Γ z (ends X)) (hh : Judges Γ h (point z)) :
    Judges Γ (mk z h) V :=
  Display.pairTyped (endsTyped (xTyped Γ)) (relTyped Γ) hz
    (hh.conv ((relTyped Γ).applyFn hz) (relBeta z).symm)

end RSTT.FlatParameters.Derivation.NamedArrows
