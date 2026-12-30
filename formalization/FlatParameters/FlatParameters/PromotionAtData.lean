import FlatParameters.PromotionUnique

/-! Use the computed extension on arbitrary prescribed sides. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Extension
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 27000
set_option maxHeartbeats 5300000

open Corners.Trace
open Corners.Trace.Rows (D H A)

def unit := literalUnit D H
def context (Γ : Env) := (((complete Γ).bind (Rows.J 4)).bind (Rows.C 5)).bind (unit 6)
def restAt := arr input output

theorem dVar (Γ : Env) : Judges (context Γ) (D 7) Input.d :=
  ((((((Judges.here (Γ:=Γ) (a:=Input.d)).wk Input.h).wk (rez 2)).wk (seg 3)).wk
    (Rows.J 4)).wk (Rows.C 5)).wk (unit 6)
theorem hVar (Γ : Env) : Judges (context Γ) (H 7) (rows D 7) :=
  (((((Judges.here (Γ:=Γ.bind Input.d) (a:=Input.h)).wk (rez 2)).wk (seg 3)).wk
    (Rows.J 4)).wk (Rows.C 5)).wk (unit 6)
theorem jVar (Γ : Env) : Judges (context Γ) (.var 2) (Rows.J 7) :=
  ((Judges.here (Γ:=complete Γ) (a:=Rows.J 4)).wk (Rows.C 5)).wk (unit 6)
theorem cVar (Γ : Env) : Judges (context Γ) (.var 1) (Rows.C 7) :=
  (Judges.here (Γ:=(complete Γ).bind (Rows.J 4)) (a:=Rows.C 5)).wk (unit 6)
theorem uVar (Γ : Env) : Judges (context Γ) (.var 0) (unit 7) := Judges.here

def starting := Expr.two .app (evaluate startLocal (D 7) (H 7)) (.var 0)
def accepted := evaluate (evaluate localSide (D 7) (H 7)) (.var 2) (.var 1)
def witness := Expr.two .app (evaluate boundLocal (D 7) (H 7)) (.var 0)

theorem startingTyped (Γ : Env) : Judges (context Γ) starting (markedAt I lo low D (M D H) 7) :=
  (((startLocalTyped (context Γ)).app (dVar Γ)).app (hVar Γ)).app (uVar Γ)
theorem witnessTyped (Γ : Env) : Judges (context Γ) witness (two bearing D (M D H) 7) :=
  (((boundLocalTyped (context Γ)).app (dVar Γ)).app (hVar Γ)).app (uVar Γ)
theorem acceptedTyped (Γ : Env) : Judges (context Γ) accepted (admit 7) := by
  have s : Judges (context Γ) accepted (compare 7) :=
    ((((localSideTyped (context Γ)).app (dVar Γ)).app (hVar Γ)).app (jVar Γ)).app (cVar Γ)
  have t : Judges (context Γ) (admit 7) (.univ 0) :=
    (((((admitTyped Γ).wk (rez 2)).wk (seg 3)).wk (Rows.J 4)).wk (Rows.C 5)).wk (unit 6)
  exact s.conv t (.bind .beta (.symm .beta))

def ready := Expr.two .app (evaluate (((remaining.wk 0).wk 0).wk 0) starting accepted) witness

theorem readyTyped (Γ : Env) : Judges (context Γ) ready (restAt 7) := by
  have h := (((remainingTyped Γ).wk (Rows.J 4)).wk (Rows.C 5)).wk (unit 6)
  exact ((h.app (startingTyped Γ)).app (acceptedTyped Γ)).app (witnessTyped Γ)

end RSTT.FlatParameters.Derivation.Promotion.Extension
