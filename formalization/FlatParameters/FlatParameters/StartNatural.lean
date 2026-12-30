import FlatParameters.StartSquare

namespace RSTT.FlatParameters.TransportStart.Action
open TT TT.Form Derivation LocalSelection
set_option maxRecDepth 39000
set_option maxHeartbeats 12500000

def assumptions (x : Form) :=
  Form.prod (Pointed.given x) (Form.prod (Realization.segal x) (TT.hasLocal x))
def step (x : Expr) := Expr.bind .lam x
  (evaluate (.two .app (Expr.two .app proof (.var 1)) (.one .fst (.var 0)))
    (.one .fst (.one .snd (.var 0))) (.one .snd (.one .snd (.var 0))))
def datum := assumptions A 1

theorem datumTyped (Γ : Env) : Judges (Γ.bind edge) datum (.univ 0) :=
  ofOld (g:=[edge]) (TT.checked 130 (by decide +kernel)) (Extends.empty.bind _)
theorem instanceTyped (Γ : Env) : Judges (Γ.bind edge) (step datum)
    (datum.fn (equivalence A 1)) := by
  have m := Judges.here (Γ:=Γ.bind edge) (a:=datum)
  have k := (proofTyped ((Γ.bind edge).bind datum)).app
    ((Judges.here (Γ:=Γ) (a:=edge)).wk datum)
  exact .lam (datumTyped Γ) (((k.app m.fst).app m.snd.fst).app m.snd.snd)

def left := (((step datum).wk 0).wk 0).wk 0
def right := ((step datum).wk 0).wk 0
def s := assumptions A 4
def t := assumptions B 4
theorem leftTyped (Γ : Env) : Judges (context Γ) left (s.fn sf) :=
  (((instanceTyped Γ).wkFn edge).wkFn transformations).wkFn preservation
theorem rightTyped (Γ : Env) : Judges (context Γ) right (t.fn tf) :=
  ((instanceTyped (Γ.bind edge)).wkFn transformations).wkFn preservation
theorem sTyped (Γ : Env) : Judges (context Γ) s (.univ 0) :=
  (((datumTyped Γ).wk edge).wk transformations).wk preservation
theorem tTyped (Γ : Env) : Judges (context Γ) t (.univ 0) :=
  ((datumTyped (Γ.bind edge)).wk transformations).wk preservation

end RSTT.FlatParameters.TransportStart.Action
