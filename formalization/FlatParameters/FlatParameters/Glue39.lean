import FlatParameters.AdjustedTransport

/-! LICS Lemma 39. Keep the construction of the map, the preservation
proof and the resulting total equivalence together. -/
namespace RSTT.FlatParameters.Derivation.TriangleAssembly
open TT
open Triangle39 (base baseTyped w₀ w₁ a₀ mid a₂)
open Categories (four coherent)
open Glue36.Applied (choices choicesTyped)
open TotalContraction (onTotal Detects)
open GluingHorn.LocalCut (localUnary)
set_option maxRecDepth 32000
set_option maxHeartbeats 5600000

variable {Γ : Env} {x a u w l e : Expr}

/-- The model really is the restriction of the iterated gluing
of the two short transports, with a shared middle vertex. -/
theorem normalEq (x a w : Expr) :
    normal x a w = Triangle39.back x (IteratedGlue.B₁ x (a₀ x a) (mid x a) (a₂ x a)
      (Triangle39.f x a (w₀ x w)) (Triangle39.g x a (w₁ x w))) := rfl

theorem commutation (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a ((base x).fn (.univ 0)))
    (hu : Judges Γ u (four (base x) a)) (hw : Judges Γ w (coherent (base x) a)) :
    ∃ p, Judges Γ p (condition x a w) :=
  byPoint AdjustedTransport.component hx ha hw hu

def conclusion (Γ : Env) (x a w : Expr) : Prop :=
  let b := normal x a w
  ∃ d h p, witness Γ x a w d ∧
    Judges Γ h (four (base x) b) ∧
    Judges Γ (.one .fst d) (RelativeGluing.Map (base x) a b) ∧
    Judges Γ (.one .fst (.one .snd d)) (GlueLift.Preserves (base x) a b (.one .fst d)) ∧
    Judges Γ (.one .snd (.one .snd d)) (onTotal (base x) a b (.one .fst d)) ∧
    Judges Γ p (.two .ident a b)

theorem glue₂ (hl : Judges Γ l (localUnary 0))
    (a4 : Judges Γ e (Glue36.A4.four 0)) (a5 : Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ s => ∃ k, Judges Δ k s))
    (hx : Judges (Γ.lock .flat) x (.univ 1))
    (ha : Judges (Γ.lock .flat) a ((base x).fn (.univ 0)))
    (hu : Judges Γ u (four (base x) a))
    (hw : Judges (Γ.lock .flat) w (coherent (base x) a)) :
    conclusion Γ x a w := by
  have x' := hx.fromLock
  have a' := ha.fromLock
  have w' := hw.fromLock
  obtain ⟨_,c⟩ := commutation x' a' hu w'
  obtain ⟨_,v⟩ := normalFour x' a' w' hl hu
  obtain ⟨d,r,m⟩ := reduction hl a4 a5 a6 hx ha hu hw c
  obtain ⟨f,p,q⟩ := GlueSquares.preserves m
  obtain ⟨_,h⟩ := GlueSquares.path (baseTyped x') a' (normalTyped x' a' w') m
  exact ⟨d,_,_,r,v,f,p,q,h⟩

/-- Use the lifts supplied by the cocartesian family itself. -/
theorem lemma39 (a4 : Judges Γ e (Glue36.A4.four 0)) (a5 : Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ s => ∃ k, Judges Δ k s))
    (units : Probes.Comparison.Units Γ) (bnd : Probes.Descent.checks units)
    (hx : Judges (Γ.lock .flat) x (.univ 1))
    (ha : Judges (Γ.lock .flat) a ((base x).fn (.univ 0)))
    (hu : Judges (Γ.lock .flat) u (four (base x) a)) :
    conclusion Γ x a (choices u) := by
  obtain ⟨_,h⟩ := Probes.Descent.locality a6 units bnd
  exact glue₂ h a4 a5 a6 hx ha hu.fromLock (choicesTyped hu)

end RSTT.FlatParameters.Derivation.TriangleAssembly
