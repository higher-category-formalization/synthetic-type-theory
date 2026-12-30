import FlatParameters.ConstantArgs

namespace RSTT.FlatParameters.Stationary
open TT Form Derivation Realization
set_option maxRecDepth 43000
set_option maxHeartbeats 15500000

def lineProof := Realization.lambda (.bind .lam (Pointed.index.wk 0) returnFace)
def lineType := Expr.bind .pi LocalSelection.edge (.bind .pi Pointed.evidence
  (.bind .pi pointwise (.bind .pi (Pointed.index.wk 0) request)))

theorem lineProofTyped (Γ : Env) : Judges Γ lineProof lineType :=
  .lam (LocalSelection.edgeTyped Γ) (.lam (Pointed.evidenceTyped Γ) (.lam
    (pointwiseTyped Γ) (.lam ((Pointed.indexTyped Γ).wk pointwise) (returnFaceTyped Γ))))

def traceAt := trace (LocalSelection.code family) (LocalSelection.code atZero)
def asConstant := (universal (LocalSelection.code family) (LocalSelection.code atZero) 4).raw
def specialize := evaluate (evaluate lineProof (family 4) rezTerm) segTerm (atZero 4)
theorem specializeTyped (Γ : Env) : Judges (stage Γ) specialize asConstant :=
  ((((lineProofTyped (stage Γ)).app (familyTyped Γ)).app (rezTermTyped Γ)).app (segTermTyped Γ)).app
    (atZeroValue Γ)

end RSTT.FlatParameters.Stationary
