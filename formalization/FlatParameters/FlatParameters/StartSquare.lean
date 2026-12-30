import FlatParameters.StartFacts

namespace RSTT.FlatParameters.TransportStart.Action
open TT TT.Form Derivation LocalSelection
set_option maxRecDepth 39000
set_option maxHeartbeats 12500000

/-- The action commutes with evaluation at zero by computation alone. -/
theorem natural : Conv (after u g p) (after u q f) := by
  refine .bind (.refl _) (.trans (.two (.refl _) .beta) (.symm ?_))
  exact .trans .beta (.trans (.two (.trans (.one .beta) .fst) (.refl _)) .beta)

def sf := invertible u a p
def tf := invertible v b q
def atZero := invertible a b g
def onArrow := invertible u v f
def product := Expr.two .app (evaluate (evaluate Factor.composite u a) b p) g
def eliminate := Expr.two .app (evaluate (evaluate Factor.Start.drop u v) b f) q
theorem compositeTyped (Γ : Env) :
    Judges (context Γ) product (sf.fn (atZero.fn (invertible u b (after u q f)))) := by
  have k := ((Factor.compositeTyped _).app (uTyped Γ)).app (aTyped Γ)
  have l : Judges (context Γ) product (sf.fn (atZero.fn (invertible u b (after u g p)))) :=
    ((k.app (bTyped Γ)).app (pTyped Γ)).app (gTyped Γ)
  have za := invertibleTyped (aTyped Γ) (bTyped Γ) (gTyped Γ)
  have sf' := invertibleTyped (uTyped Γ) (aTyped Γ) (pTyped Γ)
  have e := invertibleTyped (uTyped Γ) (bTyped Γ) (Judges.after (uTyped Γ) (qTyped Γ) (fTyped Γ))
  have z : Conv (atZero.fn (invertible u b (after u g p))) (atZero.fn (invertible u b (after u q f))) :=
    .bind (.refl atZero) (convWk (GluingHorn.mapCongr (.refl u) (.refl b) natural))
  exact l.conv (sf'.fn (za.fn e)) (.bind (.refl sf) (convWk z))
theorem eliminateTyped (Γ : Env) :
    Judges (context Γ) eliminate (tf.fn ((invertible u b (after u q f)).fn onArrow)) := by
  have k := ((Factor.Start.dropTyped _).app (uTyped Γ)).app (vTyped Γ)
  exact ((k.app (bTyped Γ)).app (fTyped Γ)).app (qTyped Γ)

end RSTT.FlatParameters.TransportStart.Action
