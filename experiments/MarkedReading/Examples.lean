import FlatParameters.MarkedForget
open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open Script Segment
set_option maxRecDepth 22000
set_option maxHeartbeats 4400000

def evaluateLift := frame 0 piT fun a u b k l q t x r =>
  piT (Segment.sections a k) fun w =>
    let f := Marked.lift 0 a u b k l q t x r
    path (app (AnchoredSections.collect 0 a u b x) (sample a f w))
      (Segment.read 0 a u b t l x r q w)

def evaluateOriginal := Marked.forgetArgs 0 piT fun a u b x k l q f w =>
  path (Segment.read 0 a u b (Marked.underlying a k f) l x (Marked.witness b f (app l b)) q w)
    (app (AnchoredSections.collect 0 a u b x) (sample a f w))

example : Every .empty (Marked.agreement 0).read evaluateLift.read := Marked.agreementTyped
example : Every .empty Marked.forget.read evaluateOriginal.read := Marked.forgetTyped
#print axioms RSTT.FlatParameters.Derivation.Marked.agreementTyped
#print axioms RSTT.FlatParameters.Derivation.Marked.forgetTyped
