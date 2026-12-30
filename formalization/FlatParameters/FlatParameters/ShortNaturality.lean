import FlatParameters.ShortCorner

namespace RSTT.FlatParameters.ShortAction
open TT TT.Form Derivation LocalSelection TransportStart TransportStart.Action
set_option maxRecDepth 39000
set_option maxHeartbeats 12500000

def readA := TransportHorn.read A 4
def readB := TransportHorn.read B 4
def diagA := TransportFactor.projection A 4
def diagB := TransportFactor.projection B 4
def triangle := transform A B F H
def c1 := app (TransportHorn.read B) (app triangle z)
def c2 := app (along A B F H) (app (TransportHorn.read A) z)
def d1 := app (TransportFactor.projection B) (app triangle z)
def d2 := app postSections (app (TransportFactor.projection A) z)
theorem readATyped (Γ : Env) : Judges (context Γ) readA (before.fn source) :=
  (((TransportHorn.readTyped Γ).wkFn edge).wkFn transformations).wkFn preservation
theorem readBTyped (Γ : Env) : Judges (context Γ) readB (afterT.fn target) :=
  ((TransportHorn.readTyped (Γ.bind edge)).wkFn transformations).wkFn preservation
theorem diagATyped (Γ : Env) : Judges (context Γ) diagA (before.fn sa) :=
  (((TransportHorn.diagTyped Γ).wkFn edge).wkFn transformations).wkFn preservation
theorem diagBTyped (Γ : Env) : Judges (context Γ) diagB (afterT.fn sb) :=
  ((TransportHorn.diagTyped (Γ.bind edge)).wkFn transformations).wkFn preservation
theorem saTyped (Γ : Env) : Judges (context Γ) sa (.univ 0) :=
  ofOld (g:=baseData) (TT.checked 80 rfl) (legal Γ)
theorem sbTyped (Γ : Env) : Judges (context Γ) sb (.univ 0) :=
  ofOld (g:=baseData) (TT.checked 80 rfl) (legal Γ)

theorem comparisons (Γ : Env) : Judges (atTriangle Γ) (eq c1 c2 5) (.univ 0) :=
  .ident ((targetTyped Γ).wk before)
    (((readBTyped Γ).wkFn before).applyFn (((carriedTyped Γ).wkFn before).applyFn .here))
    (((actTyped Γ).wkFn before).applyFn (((readATyped Γ).wkFn before).applyFn .here))
theorem edges (Γ : Env) : Judges (atTriangle Γ) (eq d1 d2 5) (.univ 0) :=
  .ident ((sbTyped Γ).wk before)
    (((diagBTyped Γ).wkFn before).applyFn (((carriedTyped Γ).wkFn before).applyFn .here))
    (((psTyped Γ).wkFn before).applyFn (((diagATyped Γ).wkFn before).applyFn .here))

theorem topBeta : Conv (app fill top 5) (c1 5) :=
  ((conversion _ _ 35).get (by decide +kernel)).down
theorem botBeta : Conv (app fill bot 5) (c2 5) :=
  ((conversion _ _ 35).get (by decide +kernel)).down
theorem diagBeta : Conv (d1 5) (d2 5) :=
  ((conversion _ _ 35).get (by decide +kernel)).down

def naturalShort := Expr.bind .lam before lifted
def naturalDiag := Expr.bind .lam before (.one .refl (d1 5))
def shortSquare := Expr.bind .pi before (eq c1 c2 5)
def diagSquare := Expr.bind .pi before (eq d1 d2 5)
theorem naturalShortTyped (Γ : Env) : Judges (context Γ) naturalShort shortSquare :=
  .lam (beforeTyped Γ)
    ((liftedTyped Γ).conv (comparisons Γ) (.two topBeta botBeta))
theorem naturalDiagTyped (Γ : Env) : Judges (context Γ) naturalDiag diagSquare := by
  have m : Judges (atTriangle Γ) (d1 5) (sb.wk 0) :=
    ((diagBTyped Γ).wkFn before).applyFn (((carriedTyped Γ).wkFn before).applyFn .here)
  exact .lam (beforeTyped Γ) (m.refl.conv (edges Γ) (.two (.refl _) diagBeta))
end RSTT.FlatParameters.ShortAction
