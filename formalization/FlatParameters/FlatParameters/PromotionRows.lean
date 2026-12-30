import FlatParameters.PromotionLocal

/-! A section of the dependent horn comparison at a normalized side.
We retain the chosen paths at the common vertex. -/

namespace RSTT.FlatParameters.Derivation.Promotion
open TT TT.Form TT.Induction Disjunction Horn Geometry Input
set_option maxRecDepth 29000
set_option maxHeartbeats 5500000

def byRows (k : Expr) := Expr.bind .lam d (.bind .lam h (.bind .lam u
  (evaluate (.two .app k (.var 2)) (t.wk 0) (.var 0))))

def alongRows (test : Form → Form → Form) :=
  all (domain I) fun D => all (rows D) fun H =>
    arr (literalUnit D H) (test D (normalized D (select D H)))

def startLocal := byRows start
def boundLocal := byRows bound

def markedRows := alongRows (markedAt I lo low)
def boundedRows := alongRows (two bearing)

theorem startLocalTyped (Γ : Env) : Judges Γ startLocal (markedRows 0) := by
  refine .lam (dTyped Γ) (.lam (hTyped Γ) (.lam (Input.unitTyped Γ) ?_))
  let Δ := (stage Γ).bind u
  have dvar : Judges Δ (.var 2) d := ((Judges.here (Γ:=Γ) (a:=d)).wk h).wk u
  have τ := (selectTyped Γ).wk u
  exact (((startTyped Δ).app dvar).app τ).app (Judges.here (Γ:=stage Γ) (a:=u))

theorem boundLocalTyped (Γ : Env) : Judges Γ boundLocal (boundedRows 0) := by
  refine .lam (dTyped Γ) (.lam (hTyped Γ) (.lam (Input.unitTyped Γ) ?_))
  let Δ := (stage Γ).bind u
  have dvar : Judges Δ (.var 2) d := ((Judges.here (Γ:=Γ) (a:=d)).wk h).wk u
  have τ := (selectTyped Γ).wk u
  exact (((boundTyped Δ).app dvar).app τ).app (Judges.here (Γ:=stage Γ) (a:=u))

end RSTT.FlatParameters.Derivation.Promotion
