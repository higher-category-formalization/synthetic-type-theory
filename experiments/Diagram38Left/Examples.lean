import FlatParameters.Diagram38Left

open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open TT LICS.Mode Diagram38
open GluingHorn.LocalCut (localUnary)
namespace Diagram38Left

/-- Cancel the actual flattened forward map on paths. This only needs
the left computation and the inputs to Corollary 37. -/
example {Γ : Env} {x c e d f p : Expr}
    (hc : Judges (Γ.lock flat) c (localUnary 0))
    (a4 : Judges (Γ.lock flat) e (Glue36.A4.four 0)) (a5 : TotalContraction.Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ z => ∃ k, Judges Δ k z))
    (hx : Judges (Γ.lock flat) x (.univ 1))
    (hd : Judges Γ d (.one .flat (input x))) (hf : Judges Γ f (.one .flat (input x)))
    (hp : Judges Γ p (.two .ident (.two .app (forward x) d) (.two .app (forward x) f))) :
    ∃ k, Judges Γ k (.two .ident d f) := by
  obtain ⟨_,b⟩ := Reverse.construct hx hc
  obtain ⟨_,l⟩ := Reverse.leftInverse hc a4 a5 a6 hx b
  have h := forwardTyped hx
  have g := Reverse.functorTyped hx b
  have a := Judges.flat (inputTyped hx)
  have q := Judges.ap g (h.applyFn hd) (h.applyFn hf) hp
  have u := g.applyFn (h.applyFn hd)
  have v := g.applyFn (h.applyFn hf)
  have r := a.reverse u hd (applyHomotopy l hd)
  exact ⟨_,a.concat hd u hf r (a.concat u v hf q (applyHomotopy l hf))⟩

end Diagram38Left
