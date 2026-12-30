import FlatParameters.ShortCancel

namespace RSTT.FlatParameters.ShortAction
open TT TT.Form Derivation LocalSelection TransportStart TransportStart.Action
set_option maxRecDepth 39000
set_option maxHeartbeats 12500000

def required (a b f : Form) :=
  Form.prod (assumptions a) (Form.prod (assumptions b)
    (Form.prod (isEquiv (app a lo) (app b lo) (app f lo))
    (Form.prod (isEquiv (app a hi) (app b hi) (app f hi))
    (Form.prod (ShortEdges.lower a) (ShortEdges.lower b)))))
def input := required A B F 4
def afterLine (Γ : Env) := (context Γ).bind input
def conclusion := all (pow (U 0)) fun a => all (pow (U 0)) fun b =>
  all (transformation a b) fun α => arr (preserves a b α)
    (arr (required a b α)
      (isEquiv (TT.dsections a) (TT.dsections b)
        (lam (TT.dsections a) (Action.post α))))
theorem inputTyped (Γ : Env) : Judges (context Γ) input (.univ 0) :=
  ofOld (g:=baseData) (TT.checked 130 (by decide +kernel)) (legal Γ)

theorem twoArgs {Γ : Env} {x y z f : Expr} (h : Judges Γ f (x.fn (y.fn z))) (d : Expr) :
    Judges (Γ.bind d) (f.wk 0) ((x.wk 0).fn ((y.wk 0).fn (z.wk 0))) := by
  rw [← wk_fn y z]
  exact h.wkFn d
theorem threeArgs {Γ : Env} {x y z w f : Expr} (h : Judges Γ f (x.fn (y.fn (z.fn w)))) (d : Expr) :
    Judges (Γ.bind d) (f.wk 0) ((x.wk 0).fn ((y.wk 0).fn ((z.wk 0).fn (w.wk 0)))) := by
  rw [← wk_fn z w]
  exact twoArgs h d
def x0 := Expr.one .fst (.var 0)
def x1 := Expr.one .fst (.one .snd (.var 0))
def u0 := Expr.one .fst (.one .snd (.one .snd (.var 0)))
def u1 := Expr.one .fst (.one .snd (.one .snd (.one .snd (.var 0))))
def extra := Expr.one .snd (.one .snd (.one .snd (.one .snd (.var 0))))
def firstMap := Expr.two .app (evaluate (Action.operation.wk 0) x0 x1) u0
def shortMap := evaluate (raw.wk 0) firstMap u1
def triple (e a b c : Expr) := Expr.two .app (evaluate e a b) c
def cross := triple (cancelShort.wk 0)
  (.two .app (sidesA.wk 0) (.one .fst extra)) (.two .app (sidesB.wk 0) (.one .snd extra)) shortMap
def onLine := triple (cancelDiag.wk 0) (.two .app (pickA.wk 0) x0) (.two .app (pickB.wk 0) x1) cross
def proof := Expr.bind .lam edge (.bind .lam edge (.bind .lam transformations
  (.bind .lam preservation (.bind .lam input onLine))))
theorem firstMapTyped (Γ : Env) :
    Judges (afterLine Γ) firstMap (onArrow.wk 0) := by
  have m := Judges.here (Γ:=context Γ) (a:=input)
  have k := threeArgs (Action.operationTyped Γ) input
  exact ((k.applyFn m.fst).applyFn m.snd.fst).applyFn m.snd.snd.fst
theorem shortMapTyped (Γ : Env) : Judges (afterLine Γ) shortMap (out.wk 0) := by
  have m := Judges.here (Γ:=context Γ) (a:=input)
  exact ((twoArgs (mainTyped Γ) input).applyFn (firstMapTyped Γ)).applyFn m.snd.snd.snd.fst
theorem crossTyped (Γ : Env) : Judges (afterLine Γ) cross (across.wk 0) := by
  have m := (Judges.here (Γ:=context Γ) (a:=input)).snd.snd.snd.snd
  have a := ((sidesATyped Γ).wkFn input).applyFn m.fst
  have b := ((sidesBTyped Γ).wkFn input).applyFn m.snd
  exact (((threeArgs (cancelShortTyped Γ) input).applyFn a).applyFn b).applyFn (shortMapTyped Γ)
theorem onLineTyped (Γ : Env) : Judges (afterLine Γ) onLine (goal.wk 0) := by
  have m := Judges.here (Γ:=context Γ) (a:=input)
  have a := ((pickATyped Γ).wkFn input).applyFn m.fst
  have b := ((pickBTyped Γ).wkFn input).applyFn m.snd.fst
  exact (((threeArgs (cancelDiagTyped Γ) input).applyFn a).applyFn b).applyFn (crossTyped Γ)
theorem proofTyped (Γ : Env) : Judges Γ proof (conclusion 0) :=
  .lam (edgeTyped Γ) (.lam (edgeTyped _) (.lam (transTyped Γ)
    (.lam (presTyped Γ) (.lam (inputTyped Γ) (onLineTyped Γ)))))

end RSTT.FlatParameters.ShortAction
