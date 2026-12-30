import Foundation.RSTT.Ordinary.Derived.Extension.Product

/-!
# RS v5 Theorem 4.2 for families in two shape variables

Convert the nested types by the projection β equations. This leaves
the literal family on the left and its exchange on the right.
-/

namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m k : Nat} {B : Base T n} {Γ : Ctx S n m}
  {I J K : Cube S} {φ ψ : Shape I} {χ ζ : Shape J} {δ : Shape K}
  {o : ProductOrder I J K} {X : Ty S (n+1) m} {a : Tm S (n+1) m} {f g : Tm S n m}
  {A C L R : Ty S n m} {Y : Ty S (n+2) m}

def Derivation.arrowEq (h : TyEq B Γ A C) (e : TyEq B Γ L R) :
    TyEq B Γ (.arrow A L) (.arrow C R) :=
  let d := h.regular.out.1
  .piEq d h (e.weaken (.snoc h.regular.ctx d))

def JudgmentalIso.convertRight (d : JudgmentalIso B Γ L R f g) (e : TyEq B Γ R C) :
    JudgmentalIso B Γ L C f g :=
  let l := Derivation.tyRefl d.forward.regular.out.openPi.1
  ⟨.conv d.forward (l.arrowEq e), .conv d.backward (e.arrowEq l),
    d.left, .eqConv d.right (e.arrowEq e)⟩

namespace ProductExtension

/-- The iterated family as written in 4.2, without projection redexes. -/
def nested (o : ProductOrder I J K) (φ ψ : Shape I) (χ ζ : Shape J)
    (Y : Ty S (n+2) m) (a : Tm S (n+1) m) : Ty S n m :=
  .ext φ ψ (.ext χ ζ Y (a.ps o.pairSub)) (.extLam ζ (a.ps o.pairSub))

def ofFamily (h : ProductExtension B Γ o φ ψ χ ζ δ (Y.ps o.projSub) a)
    (d : IsType ((B.over ψ).over ζ) ((Γ.ps .weaken).ps .weaken) Y) :
    JudgmentalIso B Γ (.ext δ (o.rect ψ ζ) (Y.ps o.projSub) a) (nested o φ ψ χ ζ Y a)
      (.lam (curry o ψ ζ (.var 0))) (.lam (uncurry o ψ ζ (.var 0))) :=
  let e := (o.betaFamily d h.ctx.wf).1
  let r := Derivation.extEq h.second h.innerData.ctx (.tySym e) (.refl h.innerData.boundary)
  h.iso.convertRight (.extEq h.first h.ctx r (.refl h.outerData.boundary))

/-- Exchange the independent shape variables and both membership assumptions. -/
def exchangeFamily (d : IsType ((B.over ψ).over ζ) ((Γ.ps .weaken).ps .weaken) Y)
    (w : WF B.cube B.faces) :
    IsType ((B.over ζ).over ψ) ((Γ.ps .weaken).ps .weaken) (Y.ps (.ofRen Ren.exchange)) := by
  have r := d.rebase (.swapShapes w ψ ζ)
  rw [Ctx.ps_comp, Ctx.ps_comp] at r
  rw [Ctx.ps_comp]
  exact r

theorem exchange_proj (Y : Ty S (n+2) m) :
    (Y.ps (.ofRen Ren.exchange)).ps (ProductOrder.reverse (U := J) (V := I)).projSub =
      Y.ps (ProductOrder.direct (U := I) (V := J)).projSub := by
  rw [Ty.ps_comp]
  apply congrArg (Ty.ps · Y)
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

/-- RS v5 Theorem 4.2 for a family in the original two shape variables.
The right side uses only exchange. The middle uses the two projections. -/
def ofTwoVariables (j : Shape.Inclusion T φ ψ) (k : Shape.Inclusion T χ ζ)
    (w : WFContext B Γ) (d : IsType ((B.over ψ).over ζ) ((Γ.ps .weaken).ps .weaken) Y)
    (u : HasType (B.over (pushoutProduct φ ψ χ ζ)) (Γ.ps .weaken) a
      (Y.ps (ProductOrder.direct (U := I) (V := J)).projSub)) :
    let M := Ty.ext (pushoutProduct φ ψ χ ζ) (ψ.product ζ)
      (Y.ps (ProductOrder.direct (U := I) (V := J)).projSub) a
    JudgmentalIso B Γ M (nested .direct φ ψ χ ζ Y a)
      (.lam (curry .direct ψ ζ (.var 0))) (.lam (uncurry .direct ψ ζ (.var 0))) ×
    JudgmentalIso B Γ M (nested .reverse χ ζ φ ψ (Y.ps (.ofRen Ren.exchange)) a)
      (.lam (curry .reverse ζ ψ (.var 0))) (.lam (uncurry .reverse ζ ψ (.var 0))) := by
  let c := project d w.wf (.direct (U := I) (V := J))
  refine ⟨ofFamily (direct j k w c u) d, ?_⟩
  have v := reverse j k w c u
  rw [← exchange_proj (I := I) (J := J)] at v
  have r := ofFamily v (exchangeFamily d w.wf)
  rw [exchange_proj] at r
  exact r

end ProductExtension
end RSTT.Ordinary
