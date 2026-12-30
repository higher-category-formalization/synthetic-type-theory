import Foundation.RSTT.Tope.Tuple

/-!
# The terminal cube in a context

A variable of the terminal cube can be replaced by ⋆ even when it occurs
in both the hypotheses and the conclusion. Figure 2 supplies the equality
needed on the way back. For a general cube a point in the old context
suffices to reflect weakening.
-/
namespace RSTT

variable {S : Signature} {T : Theory S} {n : Nat} {Ξ : CubeCtx S n}

/-- After instantiating the last variable with ⋆ and weakening, the newest
entry agrees with the original variable by terminality. -/
def Deriv.unit_weaken {Φ : TopeCtx S (n+1)} (i : Fin (n+1)) :
    Deriv T (Ξ.push .unit) Φ (.eq (PSub.comp (.single .unit) .weaken i) (.var i)) := by
  cases i using Fin.cases with
  | zero => exact .symm (.unit (.var 0))
  | succ i => exact .refl (.var i.succ)

namespace Entails

/-- Eliminate a terminal variable throughout a well-formed sequent. -/
theorem instUnit_iff {Φ : TopeCtx S (n+1)} {p : Tope S (n+1)}
    (hΦ : WF (Ξ.push .unit) Φ) (hp : Form (Ξ.push .unit) p) :
    Entails T (Ξ.push .unit) Φ p ↔
      Entails T Ξ (TopeCtx.subst (.single .unit) Φ) (p.inst .unit) :=
  subst_iff_of_leftInverse hΦ hp (.single .unit) (.weaken Ξ .unit) Deriv.unit_weaken

/-- A point provides a return substitution for weakening. An arbitrary
atomic cube need not come with such a point. -/
theorem weakenPoint_iff {Φ : TopeCtx S n} {p : Tope S n} {I : Cube S} {s : Point S n}
    (hΦ : WF Ξ Φ) (hp : Form Ξ p) (hs : Typed Ξ s I) :
    Entails T Ξ Φ p ↔
      Entails T (Ξ.push I) (TopeCtx.subst .weaken Φ) (p.subst .weaken) :=
  subst_iff_of_leftInverse hΦ hp (.weaken Ξ I) (.single hs) (fun i => .refl (.var i))

end Entails
end RSTT
