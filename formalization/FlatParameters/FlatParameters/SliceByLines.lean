import FlatParameters.LocalPropositions
import FlatParameters.GluingCoherence

/-! The projection instance now needs just the line condition and
the interval estimate. In particular no comparison for a subtype is an input. -/
namespace RSTT.FlatParameters.Directed
open TT LICS.Mode Categories Derivation.GluingHorn
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

def byLines (p v w : Expr) := fromCoherent p Realization.labels v w
variable {Γ : Env} {v p w d i : Expr}

theorem byLinesTyped (hp : Judges (Γ.lock flat) p TT.cat)
    (hv : Judges (Γ.lock flat) v (unary 0))
    (hw : Judges (Γ.lock flat) w (coherentTest (.one .fst p))) :
    Judges Γ (byLines p v w) (((Expr.one .fst p).fn TT.cat).fn (sliceOf p)) :=
  fromCoherentTyped hp (Realization.labelsTyped Γ) hv hw

theorem readsByLines (hp : Judges (Γ.lock flat) p TT.cat)
    (hv : Judges (Γ.lock flat) v (unary 0))
    (hw : Judges (Γ.lock flat) w (coherentTest (.one .fst p)))
    (hd : Judges Γ d ((Expr.one .fst p).fn TT.cat)) (hi : Judges Γ i I) :
    Judges Γ (reads (.one .fst p) d (name (.one .fst p)
      (.one .introFlat (insertPoints p (addInner p v w)))) i)
      (.two .ident (.one .fst (.two .app (.one .fst (.two .app (byLines p v w) d)) i))
        (family (.one .fst p) d i)) :=
  readsFromCoherent hp (Realization.labelsTyped Γ) hv hw hd hi

end RSTT.FlatParameters.Directed
