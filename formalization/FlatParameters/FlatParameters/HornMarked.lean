import FlatParameters.HornDecoration
import FlatParameters.FactorLong
import FlatParameters.ShortEdges

namespace RSTT.FlatParameters.TransportHorn
open TT TT.Form Derivation LocalSelection TransportFactor
set_option maxRecDepth 39000
set_option maxHeartbeats 12500000

def marked (a : Form) :=
  Form.sum (ShortEdges.pairing a) fun z => TT.localEdge a (fst z)
def read (a : Form) := lam (flagged a) fun z =>
  pair (marked a) (app (ShortEdges.map a) (fst z)) (snd z)
def tested (a : Form) := isEquiv (flagged a) (marked a) (read a)
def only (a : Form) := arr (ShortEdges.lower a) (tested a)
def rule := all (pow (U 0)) only
def A := free 0
def z := free 1
def rim := ShortEdges.pairing A 1
def op := ShortEdges.map A 1
def mark (a : Form) := lam (ShortEdges.pairing a) fun v => TT.localEdge a (fst v)
def d := mark A 1
def along (a : Form) := Form.sum (TT.dtriangle a) fun t => app (mark a) (app (ShortEdges.map a) t)
def tagged (a : Form) := Form.sum (ShortEdges.pairing a) (app (mark a))
def output (a : Form) := lam (along a) fun t =>
  pair (tagged a) (app (ShortEdges.map a) (fst t)) (snd t)
def sourceTest (a : Form) :=
  arr (isEquiv (TT.dtriangle a) (ShortEdges.pairing a) (ShortEdges.map a))
    (isEquiv (along a) (tagged a) (output a))
def raw := evaluate (evaluate (shift 0 Slice.extend.read) (LocalSelection.triangles 1) rim) op d
theorem rimTyped (Γ : Env) : Judges (Γ.bind edge) rim (.univ 0) :=
  ofOld (g:=[edge]) (TT.checked 70 rfl) (Extends.empty.bind _)
theorem opTyped (Γ : Env) :
    Judges (Γ.bind edge) op ((LocalSelection.triangles 1).fn rim) :=
  ofOld (g:=[edge]) (TT.checked 100 (by decide +kernel)) (Extends.empty.bind _)
theorem dTyped (Γ : Env) : Judges (Γ.bind edge) d (rim.fn (.univ 0)) :=
  ofOld (g:=[edge]) (TT.checked 120 (by decide +kernel)) (Extends.empty.bind _)
theorem rawTyped (Γ : Env) : Judges (Γ.bind edge) raw (sourceTest A 1) := by
  have k := Slice.extendTyped.closed 0 (Γ.bind edge)
  exact (((k.app (trianglesTyped Γ)).app (rimTyped Γ)).app (opTyped Γ)).app (dTyped Γ)

end RSTT.FlatParameters.TransportHorn
