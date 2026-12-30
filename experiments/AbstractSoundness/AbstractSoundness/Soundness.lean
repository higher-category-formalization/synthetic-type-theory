import Foundation.Semantics.Classifying.Soundness
import AbstractSoundness.Probes

namespace RSTT.Classifying
open Ordinary Semantics
variable {S : Signature} {T : Theory S} {Γ : Context T}
  {a b : Tm S Γ.n Γ.m}
local notation "⟦" t "⟧" => Quotient.mk inferInstance t

/-- A concrete set realization at the test context Γ sees precisely the
derivable term equations, using the *syntactic* family at each point. -/
theorem probe_iff (A : Code Γ) (x : HasType Γ.base Γ.tel a A.expr)
    (y : HasType Γ.base Γ.tel b A.expr) :
    let r : Name (probe (N := model T) Γ) A :=
      probe.classify (N := model T) (X := Γ) Γ ⟦A⟧
    interpret r x = interpret r y ↔ Nonempty (TmEq Γ.base Γ.tel a b A.expr) :=
  (probe.detects (term A x) (term A y)).trans (term_eq_iff A x y)

end RSTT.Classifying
