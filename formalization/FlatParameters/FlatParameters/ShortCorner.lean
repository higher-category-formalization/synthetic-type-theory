import FlatParameters.ShortTriangles

namespace RSTT.FlatParameters.ShortAction
open TT TT.Form Derivation LocalSelection TransportStart TransportStart.Action
set_option maxRecDepth 39000
set_option maxHeartbeats 12500000

def order := Form.le lo hi
def l := app (constant .botLe) hi
def r := app (constant .leTop) lo
def c := app₂ (fst z) hi lo
def j := app F hi
def tail := lam order fun p => app j (app c p)
def cmp := ShortEdges.actual.compare
def ca := app A hi
def cb := app B hi
def initial := app j (app c l)
def final := app j (app c r)
def boundary := eq initial final
def top := binary .ap tail cmp
def bot := binary .ap j (binary .ap c cmp)
def formula := eq top bot
def comp := evaluate (evaluate (evaluate (evaluate (shift 0 (Arrow.pathBody 0).read)
    (order 5) (ca 5)) (cb 5) (c 5)) (j 5) (l 5)) (r 5) (cmp 5)
theorem compTyped (Γ : Env) : Judges (atTriangle Γ) comp (formula 5) := by
  have a : Judges (atTriangle Γ) (order 5) (.univ 0) :=
    ofOld (g:=varT) (TT.checked 60 rfl) (valid Γ)
  have b : Judges (atTriangle Γ) (ca 5) (.univ 0) :=
    ofOld (g:=varT) (TT.checked 60 rfl) (valid Γ)
  have k : Judges (atTriangle Γ) (cb 5) (.univ 0) :=
    ofOld (g:=varT) (TT.checked 60 rfl) (valid Γ)
  have x : Judges (atTriangle Γ) (c 5) ((order 5).fn (ca 5)) :=
    ofOld (g:=varT) (TT.checked 60 rfl) (valid Γ)
  have y : Judges (atTriangle Γ) (j 5) ((ca 5).fn (cb 5)) :=
    ofOld (g:=varT) (TT.checked 60 rfl) (valid Γ)
  have u : Judges (atTriangle Γ) (l 5) (order 5) :=
    ofOld (g:=varT) (TT.checked 60 rfl) (valid Γ)
  have v : Judges (atTriangle Γ) (r 5) (order 5) :=
    ofOld (g:=varT) (TT.checked 60 rfl) (valid Γ)
  have w : Judges (atTriangle Γ) (cmp 5) (eq l r 5) :=
    ofOld (g:=varT) (TT.checked 60 rfl) (valid Γ)
  have e := (((Arrow.pathBodyTyped.closed 0 _).app a).app b).app k
  exact ((((e.app x).app y).app u).app v).app w
def cap := eq (app (TT.side field) hi) (app (ShortEdges.actual.last field) lo)
def pack (e : Form) := ShortEdges.actual.pack B (TT.side field) (ShortEdges.actual.last field) e

def firstPath := eq (app tail l) (app tail r)
theorem capTyped (Γ : Env) : Judges (atTriangle Γ) (cap 5) (.univ 0) :=
  ofOld (g:=varT) (TT.checked 90 (by decide +kernel)) (valid Γ)
theorem topTyped (Γ : Env) : Judges (atTriangle Γ) (top 5) (cap 5) := by
  have k : Judges (atTriangle Γ) (top 5) (firstPath 5) :=
    ofOld (g:=varT) (TT.checked 100 (by decide +kernel)) (valid Γ)
  have p : Conv (firstPath 5) (cap 5) := ((conversion _ _ 20).get (by decide +kernel)).down
  exact k.conv (capTyped Γ) p
theorem botTyped (Γ : Env) : Judges (atTriangle Γ) (bot 5) (cap 5) := by
  have k : Judges (atTriangle Γ) (bot 5) (boundary 5) :=
    ofOld (g:=varT) (TT.checked 100 (by decide +kernel)) (valid Γ)
  have p : Conv (boundary 5) (cap 5) := ((conversion _ _ 20).get (by decide +kernel)).down
  exact k.conv (capTyped Γ) p
def fill := lam cap fun e => pair (TransportHorn.marked B) (pack e) mov
def wants := TT.localEdge B (fst (pack (free 5)))
theorem fillTyped (Γ : Env) :
    Judges (atTriangle Γ) (fill 5) ((cap 5).fn (target.wk 0)) := by
  have ex : Extends ((atTriangle Γ).bind (cap 5)) ((cap 5)::varT) := Extends.bind (valid Γ) (cap 5)
  have h : Judges ((atTriangle Γ).bind (cap 5)) (pack (free 5) 6) (ShortEdges.pairing B 6) :=
    ofOld (g:=(cap 5)::varT) (TT.checked 130 (by decide +kernel)) ex
  have v : Judges ((atTriangle Γ).bind (cap 5)) (wants 6) (.univ 0) :=
    ofOld (g:=(cap 5)::varT) (TT.checked 130 (by decide +kernel)) ex
  have r : Conv (app (take B) (fst (pack (free 5))) 6) (app (take B) (TT.side field) 6) :=
    .two (.refl _) .fst
  have k : Conv (wants 6) (expected 6) := .trans (Conv.symm .beta) (.trans r .beta)
  have m := ((movedTyped Γ).conv (expectedTyped Γ) memberBeta.symm).wk (cap 5)
  exact .lam (capTyped Γ) (.pack (((targetTyped Γ).wk before).wk (cap 5)) h (m.conv v k.symm))
def lifted := Expr.two .ap (fill 5) comp
theorem liftedTyped (Γ : Env) :
    Judges (atTriangle Γ) lifted (eq (app fill top) (app fill bot) 5) :=
  .ap (fillTyped Γ) (topTyped Γ) (botTyped Γ) (compTyped Γ)
end RSTT.FlatParameters.ShortAction
