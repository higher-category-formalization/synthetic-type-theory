import Foundation.RSTT.Ordinary.Derived.Extension.ProductFaces

/-!
# Product computation on open families and terms

Use point comparison only for the two projection β equations and
the pairing η equation. The input may be typed solely on the shape.
-/
namespace RSTT.Ordinary.ProductOrder

variable {S : Signature} {T : Language S} {n m k : Nat} {B : Base T n} {Γ : Ctx S n m}
  {I J K : Cube S} {φ ψ : Shape I} {χ ζ : Shape J} {δ : Shape K}
  {o : ProductOrder I J K} {X : Ty S (n+1) m} {a : Tm S (n+1) m} {f g : Tm S n m}

private theorem single_lift (ρ : PSub S n k) (x : Point S k) :
    PSub.comp (PSub.lift ρ) (.single x) = Fin.cases x ρ := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact Point.weaken_single _ _

private theorem visit_outer (ρ : PSub S n k) (x y : Point S k) :
    PSub.comp (Fin.cases (y.subst .weaken) (PSub.lift ρ)) (.single x) =
      Fin.cases y (Fin.cases x ρ) := by
  funext i
  cases i using Fin.cases with
  | zero => exact Point.weaken_single _ _
  | succ i => exact congrFun (single_lift ρ x) i

/-- Vary the outer point first. The second comparison needs conversion
back from the intermediate fiber to the initial one. -/
def compareFamily {U : Base T k} {ρ : PSub S n k} {x x' y y' : Point S k}
    {A : Ty S (n+2) m}
    (d : IsType ((B.over ψ).over ζ) ((Γ.ps .weaken).ps .weaken) A)
    (h : BaseMap B U ρ)
    (hx : Typed U.cube x I) (hy : Typed U.cube y J)
    (hx' : Typed U.cube x' I) (hy' : Typed U.cube y' J)
    (p : Holds U (ψ.atPoint x)) (q : Holds U (ζ.atPoint y))
    (ex : Holds U (.eq x' x)) (ey : Holds U (.eq y' y)) :
    TyEq U (Γ.ps ρ) (A.ps (Fin.cases y (Fin.cases x ρ))) (A.ps (Fin.cases y' (Fin.cases x' ρ))) ×
    (∀ {b}, HasType ((B.over ψ).over ζ) ((Γ.ps .weaken).ps .weaken) b A →
    TmEq U (Γ.ps ρ) (b.ps (Fin.cases y (Fin.cases x ρ)))
      (b.ps (Fin.cases y' (Fin.cases x' ρ))) (A.ps (Fin.cases y (Fin.cases x ρ)))) := by
  let p' : Holds U (ψ.atPoint x') := ⟨h.wf, ψ.transport hx ex.proof.symm p.proof⟩
  let q' : Holds U (ζ.atPoint y') := ⟨h.wf, ζ.transport hy ey.proof.symm q.proof⟩
  let i := BaseMap.enter (B := U) h.wf ψ
  let f := (h.over ψ).assign (hy.subst i.typed) (i.holdsAt q)
  let g := (h.assign hx' p').over ζ
  let l := PointComparison.onShape hx hx' p p' ⟨h.wf, ex.proof.symm⟩
  let r := PointComparison.onShape hy hy' q q' ⟨h.wf, ey.proof.symm⟩
  have c := d.compareWith f l
  have c' := d.compareWith g r
  rw [visit_outer, visit_outer, Ctx.ps_comp, Ctx.ps_comp] at c
  rw [single_lift, single_lift, Ctx.ps_comp, Ctx.ps_comp] at c'
  refine ⟨.tyTrans c c', fun {_} t => ?_⟩
  have a := t.compareTermWith f l
  have b' := t.compareTermWith g r
  rw [visit_outer, visit_outer, Ctx.ps_comp, Ctx.ps_comp] at a
  rw [single_lift, single_lift, Ctx.ps_comp, Ctx.ps_comp] at b'
  exact .trans a (.eqConv b' (.tySym c))

variable (o : ProductOrder I J K)

private theorem recon (n : Nat) :
    PSub.comp (o.pairSub (n := n)) o.projSub =
      Fin.cases (o.pack (o.outer (.var 0)) (o.inner (.var 0))) PSub.weaken := by
  funext i
  cases i using Fin.cases <;> cases o <;> rfl

private theorem components (n : Nat) :
    PSub.comp (o.projSub (n := n)) o.pairSub =
      Fin.cases (o.inner (o.pack (.var 1) (.var 0)))
        (Fin.cases (o.outer (o.pack (.var 1) (.var 0))) (PSub.comp .weaken .weaken)) := by
  funext i
  cases i using Fin.cases with
  | zero => cases o <;> rfl
  | succ i => cases i using Fin.cases <;> cases o <;> rfl

private theorem restore (n : Nat) :
    (Fin.cases (.var 0) (Fin.cases (.var 1) (PSub.comp .weaken .weaken)) :
      PSub S (n+2) (n+2)) = Point.var := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

def betaFamily {A : Ty S (n+2) m}
    (d : IsType ((B.over ψ).over ζ) ((Γ.ps .weaken).ps .weaken) A)
    (w : WF B.cube B.faces) :
    TyEq ((B.over ψ).over ζ) ((Γ.ps .weaken).ps .weaken) A ((A.ps o.projSub).ps o.pairSub) ×
    (∀ {b}, HasType ((B.over ψ).over ζ) ((Γ.ps .weaken).ps .weaken) b A →
    TmEq ((B.over ψ).over ζ) ((Γ.ps .weaken).ps .weaken) b
      ((b.ps o.projSub).ps o.pairSub) A) := by
  let i := BaseMap.enter (B := B) w ψ
  let j := BaseMap.enter (B := B.over ψ) i.wf ζ
  let U := (B.over ψ).over ζ
  have x : Typed U.cube (.var 1) I := .var 1
  have y : Typed U.cube (.var 0) J := .var 0
  have e := compareFamily d (i.comp j) x y (o.fst (o.typed x y)) (o.snd (o.typed x y))
    (j.holdsAt (genericMember w ψ)) (genericMember i.wf ζ)
    (o.beta₁ j.wf x y) (o.beta₂ j.wf x y)
  constructor
  · have r := e.1
    rw [restore, Ty.ps_id] at r
    rw [Ctx.ps_comp, Ty.ps_comp, components]
    exact r
  · intro b t
    have r := e.2 t
    rw [restore, Tm.ps_id, Ty.ps_id] at r
    rw [Ctx.ps_comp, Tm.ps_comp, components]
    exact r

def betaTerm {A : Ty S (n+2) m} {b : Tm S (n+2) m}
    (d : HasType ((B.over ψ).over ζ) ((Γ.ps .weaken).ps .weaken) b A)
    (w : WF B.cube B.faces) :
    TmEq ((B.over ψ).over ζ) ((Γ.ps .weaken).ps .weaken) b
      ((b.ps o.projSub).ps o.pairSub) A :=
  (o.betaFamily d.regular.out w).2 d

private theorem recover (n : Nat) :
    (Fin.cases (.var 0) PSub.weaken : PSub S (n+1) (n+1)) = Point.var := by
  funext i
  cases i using Fin.cases <;> rfl

private def atEta (w : WF B.cube B.faces) (δ : Shape K) :
    PointComparison (B.over δ) (.var 0) (o.pack (o.outer (.var 0)) (o.inner (.var 0)))
      ((B.over δ).over δ) :=
  let u := genericMember (B := B) w δ
  let e := o.eta (B := B.over δ) u.context (.var 0)
  .onShape (.var 0) (o.typed (o.fst (.var 0)) (o.snd (.var 0)))
    u ⟨u.context, δ.transport (.var 0) e.proof u.proof⟩ e

def etaType (d : IsType (B.over δ) (Γ.ps .weaken) X) (w : WF B.cube B.faces) :
    TyEq (B.over δ) (Γ.ps .weaken) X ((X.ps o.pairSub).ps o.projSub) := by
  have e := d.compareWith ((BaseMap.enter w δ).over δ) (o.atEta w δ)
  rw [single_lift, single_lift, recover, Ctx.ps_id, Ty.ps_id] at e
  rw [Ty.ps_comp, recon]
  exact e

def etaTerm (d : HasType (B.over δ) (Γ.ps .weaken) a X) (w : WF B.cube B.faces) :
    TmEq (B.over δ) (Γ.ps .weaken) a ((a.ps o.pairSub).ps o.projSub) X := by
  have e := d.compareTermWith ((BaseMap.enter w δ).over δ) (o.atEta w δ)
  rw [single_lift, single_lift, recover, Ctx.ps_id, Tm.ps_id, Ty.ps_id] at e
  rw [Tm.ps_comp, recon]
  exact e

end RSTT.Ordinary.ProductOrder
