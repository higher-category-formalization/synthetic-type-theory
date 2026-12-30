import FlatParameters.PromotionConstantRows

namespace RSTT.FlatParameters.Derivation.Promotion.Squares
open TT TT.Form TT.Induction Disjunction Horn Geometry Computation
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

def bot := bottom I lo Y
def fiberBot := app bot i
def topPoint := two Q i lo
def sgBot := Triangle.atConstant (V 7) (topPoint 7)
def rzBot := app R topPoint 7

theorem atBottom : Conv (two Y i lo 7) (fiberBot 7) := .symm .beta
theorem bottomSegal : Conv (TT.segal (two Y i lo) 7) (TT.segal fiberBot 7) :=
  convSub (s:=replaceAt 0 (two Y i lo 7)) (t:=replaceAt 0 (fiberBot 7))
    (by intro k; cases k with
        | zero => exact atBottom
        | succ _ => exact .refl _) (Horn.segalType (.var 0))

theorem bottomRezk : Conv (TT.rezk (two Y i lo) 7) (TT.rezk fiberBot 7) :=
  convSub (s:=replaceAt 0 (two Y i lo 7)) (t:=replaceAt 0 (fiberBot 7))
    (by intro k; cases k with
        | zero => exact atBottom
        | succ _ => exact .refl _) Categories.complete

variable (Γ : Env) (n : Nat)
theorem botTyped : Judges (context Γ n) (bot 6) LocalSelection.edge :=
  (Corners.Trace.Rows.rowTyped .empty).replace (assigned Γ n)

theorem onSegal : Judges (context Γ n) (.bind .lam (I 0) sgBot) (Realization.segal bot 6) := by
  have k : Judges ((context Γ n).bind (I 0)) sgBot (TT.segal (two Y i lo) 7) :=
    (sgPointTyped Γ n).inst (.basic .lo)
  have a := Triangle.segalTyped (((botTyped Γ n).wkFn (I 0)).applyFn .here)
  exact .lam (.basic .interval) (k.conv a bottomSegal)
theorem onRezk : Judges (context Γ n) (.bind .lam (I 0) rzBot) (Pointed.given bot 6) := by
  have k : Judges ((context Γ n).bind (I 0)) rzBot (TT.rezk (two Y i lo) 7) :=
    (rzPointTyped Γ n).inst (.basic .lo)
  have a := (Stationary.completeTyped ((context Γ n).bind (I 0))).inst
    (((botTyped Γ n).wkFn (I 0)).applyFn .here)
  exact .lam (.basic .interval) (k.conv a bottomRezk)

def law (d w : Form) := Corners.Trace.constantValue I lo (bottom I lo d) (Corners.Trace.take d w)
theorem baseTyped : Judges (context Γ n) (applyTo (close atBase)) (law Y selected 6) := by
  have t := abstractTyped (test:=law) (atBaseTyped (context Γ n))
  exact (((t.app (yTyped Γ n)).app (rowsTyped Γ n)).app (segTyped Γ n)).app (rTyped Γ n)
theorem topTyped : Judges (context Γ n) (applyTo (close Computation.atTop)) (literalUnit Y selected 6) := by
  have t := abstractTyped (test:=literalUnit) (Computation.atTopTyped (context Γ n))
  exact (((t.app (yTyped Γ n)).app (rowsTyped Γ n)).app (segTyped Γ n)).app (rTyped Γ n)

end RSTT.FlatParameters.Derivation.Promotion.Squares
