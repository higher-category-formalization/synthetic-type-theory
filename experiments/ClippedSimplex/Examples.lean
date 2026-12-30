import FlatParameters.ClippedIdentity

/-! Clients in arbitrary open contexts use the curried cube,
its coordinate laws and the whole dependent retraction. -/
namespace RSTT.FlatParameters.Probes.Clipped.Client
open TT Threshold Points Transpose Probes.Descent LICS.Mode
variable {Γ : Env} {z : Expr} {n : Nat}

example (Γ : Env) (n : Nat) : Judges (Γ.lock flat) (clip n) (cubes n (shape n)) :=
  clipTyped _ _

example (p : Fin n → Expr) (hp : Point Γ (List.ofFn p)) (hc : Chain Γ (List.ofFn p)) :
    ∀ i : Fin n, ∃ s, Judges Γ s
      (.two .ident (.two .app (proj n i) (value (List.ofFn p) (clip n))) (p i)) :=
  atChain p hp hc

example (hz : Judges Γ z (shape n)) :
    Point Γ (projections n z) ∧ Chain Γ (projections n z) ∧
    ∃ s, Judges Γ s (.two .ident (value (projections n z) (clip n)) z) :=
  ⟨projectionsPoint hz,descending hz,roundTrip hz⟩

example (Γ : Env) (n : Nat) :
    ∃ s, Judges (Γ.lock flat) s
      (.bind .pi (shape n) (.two .ident (.two .app (action n) (.var 0)) (.var 0))) :=
  retraction _ _

example (hz : Judges Γ z (shape 0)) : ∃ t, Judges Γ t (.two .ident (.one .refl (.basic .lo)) z) :=
  emptyPath hz

example (hz : Judges Γ z (shape 3)) :
    ∃ t, Judges Γ t (.two .ident (round 3 z) z) :=
  roundTrip hz

end RSTT.FlatParameters.Probes.Clipped.Client
