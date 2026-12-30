import Foundation.RSTT.Ordinary.Derived.Extension

/-! The converse in the original, independently pinned C calculus. -/
namespace RSTT.Ordinary

variable {S : Signature} {T : Theory S} {n m : Nat} {B : Base T n} {Γ : Ctx S n m}
  {I : Cube S} {φ ψ : Shape I} {F : Ty S (n+1) m} {f : Tm S n m} {s t : Point S n}

/-- Opening a section and invoking pointOn works for any boundary. -/
def compareApplication {a : Tm S (n+1) m}
    (d : HasType B Γ f (.ext φ ψ F a))
    (hs : Typed B.cube s I) (ht : Typed B.cube t I)
    (p : Holds B (ψ.atPoint s)) (q : Holds B (ψ.atPoint t)) (e : Holds B (.eq s t)) :
    TmEq B Γ (.eval f s) (.eval f t) (F.ps (.single s)) := by
  have k := Derivation.pointOn hs ht p q e d.openSection
  simp only [Ctx.ps_comp, Tm.openSection, Tm.ps, Tm.ps_comp,
    PSub.weaken_single, Ctx.ps_id, Tm.ps_id] at k
  exact k

/-- Exactly the proposed E interface. Its last input is redundant in C. -/
def evalPoint (d : HasType B Γ f (.shapePi ψ F))
    (hs : Typed B.cube s I) (ht : Typed B.cube t I)
    (p : Holds B (ψ.atPoint s)) (q : Holds B (ψ.atPoint t)) (e : Holds B (.eq s t))
    (_h : TyEq B Γ (F.ps (.single s)) (F.ps (.single t))) :
    TmEq B Γ (.eval f s) (.eval f t) (F.ps (.single s)) :=
  compareApplication d hs ht p q e

end RSTT.Ordinary
