import Foundation.RSTT.Tope.Transport
import Foundation.RSTT.Shape.Operations

/-!
# Membership and equality of points

The equality tope transports membership under the current hypotheses.
Pulling back along provably equal points gives mutual inclusion. When
the equality requires a hypothesis, the comparison is restricted to
the corresponding subshape.
-/
namespace RSTT.Shape

variable {S : Signature} {T : Theory S} {I J : Cube S}

/-- Transport a proof of membership along an equality in the same context. -/
def transport (A : Shape I) {n : Nat} {Ξ : CubeCtx S n} {Φ : TopeCtx S n}
    {s t : Point S n} (hs : Typed Ξ s I) (e : Deriv T Ξ Φ (.eq s t))
    (d : Deriv T Ξ Φ (A.atPoint s)) : Deriv T Ξ Φ (A.atPoint t) :=
  Deriv.transport (τ := fun _ => t) A.form (.singleton hs) (fun _ => e) d

variable {s t : Point S 1}

def preimageCongr (A : Shape I) (hs : Typed (CubeCtx.single J) s I)
    (ht : Typed (CubeCtx.single J) t I) (e : Deriv T (CubeCtx.single J) [] (.eq s t)) :
    Same T (A.preimage hs) (A.preimage ht) :=
  ⟨⟨Deriv.transportHyp (τ := fun _ => t) A.form (.singleton hs) (fun _ => e)⟩,
   ⟨Deriv.transportHyp (τ := fun _ => s) A.form (.singleton ht) (fun _ => e.symm)⟩⟩

private def restrictPreimage (A : Shape I) (C : Shape J) (hs : Typed (CubeCtx.single J) s I)
    (ht : Typed (CubeCtx.single J) t I) (e : Deriv T (CubeCtx.single J) [C.pred] (.eq s t)) :
    Inclusion T (C.inter (A.preimage hs)) (C.inter (A.preimage ht)) :=
  let l := Inclusion.interLeft (T := T) C (A.preimage hs)
  let r := Inclusion.interRight (T := T) C (A.preimage hs)
  l.intoInter ⟨A.transport hs (e.applyTo l.proof) r.proof⟩

/-- An equality valid on C permits replacing the point on C alone. -/
def preimageCongrOn (A : Shape I) (C : Shape J) (hs : Typed (CubeCtx.single J) s I)
    (ht : Typed (CubeCtx.single J) t I) (e : Deriv T (CubeCtx.single J) [C.pred] (.eq s t)) :
    Same T (C.inter (A.preimage hs)) (C.inter (A.preimage ht)) :=
  ⟨restrictPreimage A C hs ht e, restrictPreimage A C ht hs e.symm⟩

namespace Inclusion

variable {A B : Shape I}

/-- Converse to `Inclusion.apply`. Use the generic point with membership
in the smaller shape as its only hypothesis. -/
def ofApply (h : ∀ {n : Nat} {Ξ : CubeCtx S n} {Φ : TopeCtx S n} {u : Point S n},
    Typed Ξ u I → Deriv T Ξ Φ (A.atPoint u) → Deriv T Ξ Φ (B.atPoint u)) :
    Inclusion T A B := by
  have hv : Typed (CubeCtx.single I) (.var 0) I := .var 0
  have d := h (Φ := [A.atPoint (.var 0)]) hv (.hyp .here (A.atPoint_form hv))
  rw [A.atPoint_var, B.atPoint_var] at d
  exact ⟨d⟩

/-- The same criterion phrased entirely in well-formed sequents. -/
theorem iff_forall_atPoint : Nonempty (Inclusion T A B) ↔
    ∀ {n : Nat} {Ξ : CubeCtx S n} {Φ : TopeCtx S n} {u : Point S n},
      Typed Ξ u I → Entails T Ξ Φ (A.atPoint u) → Entails T Ξ Φ (B.atPoint u) := by
  constructor
  · rintro ⟨d⟩ n Ξ Φ u hu ⟨a⟩
    exact ⟨⟨a.context, d.apply hu a.proof⟩⟩
  · intro h
    have hv : Typed (CubeCtx.single I) (.var 0) I := .var 0
    have hA := A.atPoint_form hv
    have d := h (Φ := [A.atPoint (.var 0)]) hv ⟨⟨WF.single hA, .hyp .here hA⟩⟩
    rw [A.atPoint_var, B.atPoint_var] at d
    exact nonempty_iff.mpr d

end Inclusion
end RSTT.Shape
