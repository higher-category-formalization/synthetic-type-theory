import Foundation.RSTT.Displayed.Derived.Extension.ProductFaces
import Foundation.RSTT.Simplicial

/-! How far (2.2) alone reaches. All rule parameters below are explicit. -/
namespace RSTT.Displayed

variable {S : Signature} {T : Theory S} {n m : Nat} {B : Base T n} {Γ : Ctx S n m}
  {I : Cube S} {φ ψ : Shape I} {F : Ty S (n+1) m} {a b : Tm S (n+1) m}
  {s t : Point S n} {f : Tm S n m}

/-- Cut a redundant membership hypothesis before invoking (2.2).
This works even if the ordinary context depends on the point. -/
def compareRedundant {Δ : Ctx S (n+1) m}
    (d : HasType (B.over ψ) Δ a F)
    (all : Holds (B.up I) (ψ.atPoint (.var 0)))
    (hs : Typed B.cube s I) (ht : Typed B.cube t I) (e : Holds B (.eq s t)) :
    TmEq B (Δ.ps (.single s)) (a.ps (.single s)) (a.ps (.single t)) (F.ps (.single s)) :=
  .point hs ht e (d.cut all)

/-- Includes ordinary arrows on Δ¹ (e.g. the diagonal comparison in §5).
The equality of the two arguments may depend on a face. -/
def fullEval (u : HasType B Γ f (.ext φ (.full I) F a))
    (hs : Typed B.cube s I) (ht : Typed B.cube t I) (e : Holds B (.eq s t)) :
    TmEq B Γ (.eval f s) (.eval f t) (F.ps (.single s)) := by
  have h := compareRedundant u.openSection
    ⟨(BaseMap.weaken (B := B) e.context I).wf, .truth⟩ hs ht e
  simp only [Ctx.ps_comp, Tm.openSection, Tm.ps, Tm.ps_comp,
    PSub.weaken_single, Ctx.ps_id, Tm.ps_id] at h
  exact h

/-- Two boundary computations suffice if the prescribed data are comparable.
For example, the data can come from a whole-cube family, or be constant. -/
def byBoundary (u : HasType B Γ f (.ext φ ψ F a))
    (hs : Typed B.cube s I) (ht : Typed B.cube t I)
    (p : Holds B (φ.atPoint s)) (q : Holds B (φ.atPoint t))
    (c : TyEq B Γ (F.ps (.single s)) (F.ps (.single t)))
    (r : TmEq B Γ (a.ps (.single s)) (a.ps (.single t)) (F.ps (.single s))) :
    TmEq B Γ (.eval f s) (.eval f t) (F.ps (.single s)) :=
  .trans (.boundary u hs p) (.trans r (.eqConv (.sym (.boundary u ht q)) (.tySym c)))

/-- A proposed congruence for shape application has a cost.
Given it and fiber conversion, β already recovers comparison for any
body with a pulled-back ordinary context. This is conditional. -/
def fromEvaluation (w : WFContext B Γ) (d : HasType (B.over ψ) (Γ.ps .weaken) b F)
    (hs : Typed B.cube s I) (ht : Typed B.cube t I)
    (p : Holds B (ψ.atPoint s)) (q : Holds B (ψ.atPoint t)) (e : Holds B (.eq s t))
    (fiber : TyEq B Γ (F.ps (.single s)) (F.ps (.single t)))
    (compare : ∀ {g}, HasType B Γ g (.shapePi ψ F) → Holds B (.eq s t) →
      TmEq B Γ (.eval g s) (.eval g t) (F.ps (.single s))) :
    TmEq B Γ (b.ps (.single s)) (b.ps (.single t)) (F.ps (.single s)) :=
  let h := emptyData w d.regular.out
  let r := Derivation.abortEq (genericMember w.wf (.empty I) (B := B))
    (d.restrict w.wf h.inclusion)
  let β {x : Point S n} := Derivation.extBeta (s := x) h.inclusion w h.family h.boundary d r
  .trans (.sym (β hs p)) (.trans (compare (.shapeLam w d) e) (.eqConv (β ht q) (.tySym fiber)))

end RSTT.Displayed
