import FlatParameters.PrincipalComposition
open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open TT.Form TT.Induction Disjunction CutComposition
set_option maxRecDepth 25000
set_option maxHeartbeats 6200000

def evaluateAt (p : Form) :=
  lam Form.I fun j => lam Form.I fun i => two p i (two cutAt j i)

def compTest :=
  all (arr Form.I (U 0)) fun t =>
  arr (all Form.I fun i => TT.segal (app t i))
  (all (Principal.mapsOn Form.I Relative.Lattice.meet t) fun p =>
  all (Principal.mapsOn Form.I Relative.Lattice.meet t) fun q =>
  arr (eq (app (app (Principal.traceMap t) p) Form.hi)
    (app (app (Principal.traceMap t) q) Form.lo))
    (sum (arr TT.simplex (all Form.I (app t))) fun u =>
      Form.prod (Principal.along TT.edge01 u (app (Principal.traceMap t) p))
        (Form.prod (Principal.along TT.edge12 u (app (Principal.traceMap t) q))
          (sum (Principal.mapsOn Form.I Relative.Lattice.meet t) fun z =>
            Principal.along TT.diagonal u (app (Principal.traceMap t) z)))))

example (Γ : Env) : Judges Γ Principal.composition (compTest 0) := Principal.compositionTyped Γ

example (t : Form) : Principal.traceMap t =
    lam (Principal.mapsOn Form.I Relative.Lattice.meet t) evaluateAt := rfl

#print axioms RSTT.FlatParameters.Derivation.Principal.compositionTyped
