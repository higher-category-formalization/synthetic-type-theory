import FlatParameters.StartAction
import FlatParameters.StartCancel

namespace RSTT.FlatParameters.TransportStart.Action
open TT TT.Form Derivation LocalSelection
set_option maxRecDepth 39000
set_option maxHeartbeats 12500000

def extent (Γ : Env) :=
  Extends (context Γ) [preservation,transformations,edge,edge]
theorem legal (Γ : Env) : extent Γ :=
  Extends.bind (Extends.bind (Extends.bind (Extends.bind Extends.empty _) _) _) _
theorem aTyped (Γ : Env) : Judges (context Γ) a (.univ 0) :=
  ofOld (g:=[preservation,transformations,edge,edge]) (TT.checked 60 rfl) (legal Γ)
theorem bTyped (Γ : Env) : Judges (context Γ) b (.univ 0) :=
  ofOld (g:=[preservation,transformations,edge,edge]) (TT.checked 60 rfl) (legal Γ)
theorem gTyped (Γ : Env) : Judges (context Γ) g (a.fn b) :=
  ofOld (g:=[preservation,transformations,edge,edge]) (TT.checked 60 rfl) (legal Γ)

def over (x : Form) := selected x 1
theorem atLine (Γ : Env) : Judges (Γ.bind edge) (over A) (.univ 0) :=
  ofOld (g:=[edge]) (TT.checked 110 (by decide +kernel)) (Extends.empty.bind _)
theorem projectTyped (Γ : Env) :
    Judges (Γ.bind edge) (project A 1) ((over A).fn (app A lo 1)) :=
  ofOld (g:=[edge]) (TT.checked 110 (by decide +kernel)) (Extends.empty.bind _)
theorem uTyped (Γ : Env) : Judges (context Γ) u (.univ 0) :=
  (((atLine Γ).wk edge).wk transformations).wk preservation
theorem vTyped (Γ : Env) : Judges (context Γ) v (.univ 0) :=
  ((atLine (Γ.bind edge)).wk transformations).wk preservation
theorem pTyped (Γ : Env) : Judges (context Γ) p (u.fn a) :=
  (((projectTyped Γ).wkFn edge).wkFn transformations).wkFn preservation
theorem qTyped (Γ : Env) : Judges (context Γ) q (v.fn b) :=
  ((projectTyped (Γ.bind edge)).wkFn transformations).wkFn preservation

end RSTT.FlatParameters.TransportStart.Action
