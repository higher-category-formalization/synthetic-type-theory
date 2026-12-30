import FlatParameters.RhoRestriction

/-! Expand the total source, the boundary object, the action of
restriction and the two independent identifications of the first edge. -/

open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open TT.Form TT.Induction Disjunction Horn Promotion Promotion.Geometry
open Promotion.Rho Promotion.Rho.Family
set_option maxRecDepth 32000
set_option maxHeartbeats 6700000

namespace RhoExamples

def diagramSpace := Form.sum triangles (app P)
def boundarySpace := Form.sum triangles (app Q)
def underlying := lam diagramSpace fun x =>
  pair boundarySpace (fst x) (two K (fst x) (snd x))
def tagAt (e : Form) := lam boundarySpace fun y => eq (app edge y) e
def sourceAt (e : Form) := Form.sum diagramSpace fun x => app (tagAt e) (app underlying x)
def targetAt (e : Form) := Form.sum boundarySpace (app (tagAt e))
def mapAt (e : Form) := lam (sourceAt e) fun w =>
  pair (targetAt e) (app underlying (fst w)) (snd w)
def expanded := all (arr I (Form.sum Squares.X (app Squares.A))) fun e =>
  arr (app isLocal e) (isEquiv (sourceAt e) (targetAt e) (mapAt e))

example (Γ : Env) : Judges Γ (totalFixed 0) (hypotheses 0 (expanded 5)) :=
  smallBase Γ
example (Γ : Env) : Judges Γ (totalFixed 1) (hypotheses 1 (expanded 5)) :=
  largeBase Γ

example : Conv (app isLocal (free 5) 6)
    (TT.localEdge (lam I fun i => app Squares.A (fst (app (free 5) i)))
      (lam I fun i => snd (app (free 5) i)) 6) :=
  .trans .beta .beta

end RhoExamples
