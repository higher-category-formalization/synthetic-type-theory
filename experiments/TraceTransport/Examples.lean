import FlatParameters.TraceSpecial
open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open Script Sorting
set_option maxRecDepth 44000
set_option maxHeartbeats 6900000

example (Γ : Env) : Judges (Realization.context Γ) Realization.assembled
    Realization.markedComposition := Realization.assembledTyped Γ

example : Every .empty Trace.move.read (Trace.moveType 0).read := Trace.moveTyped

example (a b e t f g d z v r : Script) :
    Compose.comp a b e t f g d z v r =
    piT v fun p => piT v fun q =>
      arr (path (bin r p e) (bin r q b)) (sig (arr t z) fun h =>
        prod (Inverses.agree a f h (app r p))
          (prod (Inverses.agree a g h (app r q))
            (sig v fun k => Inverses.agree a d h (app r k)))) := rfl

#print axioms Realization.assembledTyped
#print axioms Trace.bridgeTyped
