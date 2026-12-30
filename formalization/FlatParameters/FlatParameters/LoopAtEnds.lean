import FlatParameters.TraceSpecial

namespace RSTT.FlatParameters.Realization
open TT Form Derivation
set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

def coord := Expr.two .app (evaluate (shift 0 (Sorting.coordinatePath 0).read)
  I (.basic .meet)) (.basic .orderUnique)

def around (v t : Expr) := evaluate (evaluate (evaluate (evaluate coord v v)
  (.two .app (.basic .leSelf) v) v) (.one .refl v) v) (.one .refl v) t

def endsAt (i : Form) (f : Form) := eq (app TT.diagonal i) (app f i) 0
def cb := around (.basic .lo) (.two .app (.basic .botLe) (.basic .lo))
def ce := around (.basic .hi) (.two .app (.basic .leTop) (.basic .hi))

theorem cbTyped (Γ : Env) : Judges Γ cb (endsAt Form.lo TT.edge01) := by
  have p := ((Sorting.coordinatePathTyped.closed 0 Γ).app (.basic .interval)).app (.basic .meet)
  have h := (((p.app (.basic .orderUnique)).app (.basic .lo)).app (.basic .lo))
  have l := (Judges.basic (g:=Γ) .leSelf).app (.basic .lo)
  have k := (((h.app l).app (.basic .lo)).app (.refl (.basic .lo))).app (.basic .lo)
  have s := (k.app (.refl (.basic .lo))).app ((Judges.basic .botLe).app (.basic .lo))
  have a : Judges Γ (endsAt Form.lo TT.edge01) (.univ 0) := closed (TT.checked 70 rfl) Γ
  exact s.conv a (.two (.symm .beta) (.symm .beta))

theorem ceTyped (Γ : Env) : Judges Γ ce (endsAt Form.hi TT.edge12) := by
  have p := ((Sorting.coordinatePathTyped.closed 0 Γ).app (.basic .interval)).app (.basic .meet)
  have h := (((p.app (.basic .orderUnique)).app (.basic .hi)).app (.basic .hi))
  have l := (Judges.basic (g:=Γ) .leSelf).app (.basic .hi)
  have k := (((h.app l).app (.basic .hi)).app (.refl (.basic .hi))).app (.basic .hi)
  have s := (k.app (.refl (.basic .hi))).app ((Judges.basic .leTop).app (.basic .hi))
  have a : Judges Γ (endsAt Form.hi TT.edge12) (.univ 0) := closed (TT.checked 70 rfl) Γ
  exact s.conv a (.two (.symm .beta) (.symm .beta))

end RSTT.FlatParameters.Realization
