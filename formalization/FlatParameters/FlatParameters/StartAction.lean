import FlatParameters.StartLine

namespace RSTT.FlatParameters.TransportStart.Action
open TT TT.Form Derivation LocalSelection
set_option maxRecDepth 39000
set_option maxHeartbeats 12500000

def transformation (a b : Form) := all I fun i => arr (app a i) (app b i)
def post (f t : Form) := lam I fun i => app (app f i) (app t i)
def preserves (a b f : Form) := all (TT.dsections a) fun t =>
  arr (TT.localEdge a t) (TT.localEdge b (post f t))
def onMarked (a b f h : Form) := lam (selected a) fun z =>
  pair (selected b) (post f (fst z)) (app (app h (fst z)) (snd z))

def A := free 0
def B := free 1
def F := free 2
def H := free 3
def transformations := transformation A B 2
def preservation := preserves A B F 3
def base (Γ : Env) := (Γ.bind edge).bind edge
def maps (Γ : Env) := (base Γ).bind transformations
def context (Γ : Env) := (maps Γ).bind preservation
def u := selected A 4
def v := selected B 4
def a := app A lo 4
def b := app B lo 4
def p := project A 4
def q := project B 4
def g := app F lo 4
def f := onMarked A B F H 4

theorem transTyped (Γ : Env) : Judges (base Γ) transformations (.univ 0) :=
  ofOld (g:=[edge,edge]) (TT.checked 70 (by decide +kernel)) (Extends.bind (Extends.bind Extends.empty _) _)
theorem presTyped (Γ : Env) : Judges (maps Γ) preservation (.univ 0) :=
  ofOld (g:=[transformations,edge,edge]) (TT.checked 115 (by decide +kernel))
    (Extends.bind (Extends.bind (Extends.bind Extends.empty _) _) _)
theorem fTyped (Γ : Env) : Judges (context Γ) f (u.fn v) :=
  ofOld (g:=[preservation,transformations,edge,edge]) (TT.checked 130 (by decide +kernel))
    (Extends.bind (Extends.bind (Extends.bind (Extends.bind Extends.empty _) _) _) _)

end RSTT.FlatParameters.TransportStart.Action
