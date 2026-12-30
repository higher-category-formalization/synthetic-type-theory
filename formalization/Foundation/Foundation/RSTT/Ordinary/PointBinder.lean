import Foundation.RSTT.Ordinary.Substitution
import Foundation.RSTT.Tope.Congruence

/-!
# A point comparison under an extension binder

A comparison point u precedes the bound point t in the source. After
exchange, the face for t is independent of u, as required by (2.2).
For the shape-relative variant the face for u must also be carried
over the exchange. The comparison induction keeps track of which
point rule is being applied.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n k m : Nat} {B : Base T n}
  {D : Base T k} {I J : Cube S} {s t : Point S n} {ρ : PSub S k (n+1)}

def BaseMap.swapOver (w : WF B.cube B.faces) (I : Cube S) (ψ : Shape J) :
    BaseMap ((B.up I).over ψ) ((B.over ψ).up I) (.ofRen Ren.exchange) := by
  -- The boundary predicate refers only to t. Both old weakenings
  -- commute with exchange on all variables of the ambient context.
  let h := (TypedRen.exchange B.cube I J).toSub
  have e : TopeCtx.subst (.ofRen Ren.exchange) ((B.up I).over ψ).faces =
      ((B.over ψ).up I).faces := by
    change (ψ.atPoint (.var 0)).subst (.ofRen Ren.exchange) ::
      TopeCtx.subst (.ofRen Ren.exchange) (TopeCtx.subst .weaken (TopeCtx.subst .weaken B.faces)) =
      (ψ.atPoint (.var 0)).subst .weaken ::
      TopeCtx.subst .weaken (TopeCtx.subst .weaken B.faces)
    simp only [Shape.atPoint_subst, TopeCtx.subst_comp]
    rfl
  let v := (BaseMap.weaken (B := B.over ψ) (BaseMap.enter w ψ (B := B)).wf I).wf
  refine ⟨h, v, ?_⟩
  intro p i
  have q := i.map (Tope.subst (.ofRen Ren.exchange))
  change Slot (TopeCtx.subst (.ofRen Ren.exchange) ((B.up I).over ψ).faces) _ at q
  rw [e] at q
  exact bySlot v q

def BaseMap.crossBinder (h : BaseMap D (B.up I) ρ) (w : WF B.cube B.faces)
    (ψ : Shape J) : BaseMap (D.over ψ) ((B.over ψ).up I)
      (PSub.comp (.lift ρ) (.ofRen Ren.exchange)) :=
  (h.over ψ).comp (.swapOver w I ψ)

/-- Exchange two shape variables and the two independent membership
hypotheses. The ambient faces are handled by the unrestricted swap. -/
def BaseMap.swapShapes (w : WF B.cube B.faces) (φ : Shape I) (ψ : Shape J) :
    BaseMap ((B.over φ).over ψ) ((B.over ψ).over φ) (.ofRen Ren.exchange) := by
  let h := BaseMap.swapOver (B := B) w I ψ
  let v := (BaseMap.enter (B := B.over ψ) (BaseMap.enter (B := B) w ψ).wf φ).wf
  refine ⟨h.typed, v, ?_⟩
  intro p i
  cases i with
  | here =>
    have q := bySlot (T := T) v (.there .here)
    rw [Shape.atPoint_subst] at q ⊢
    exact q
  | there i =>
    cases i with
    | here =>
      rw [Tope.subst_comp, Shape.atPoint_subst]
      exact bySlot v .here
    | there i => exact (h.faces p (.there i)).weaken v.head

theorem swap_single (s : Point S n) :
    PSub.comp (.ofRen Ren.exchange) (.single (s.subst .weaken)) =
      PSub.lift (.single s) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

theorem crossed_point (ρ : PSub S k (n+1)) (s : Point S n) :
    PSub.comp (PSub.comp (.lift ρ) (.ofRen Ren.exchange)) (.single (s.subst .weaken)) =
      PSub.lift (PSub.comp ρ (.single s)) := by
  rw [PSub.comp_assoc, swap_single, PSub.lift_comp]

variable {U : Base T (n+1)}

namespace PointComparison

def left (r : PointComparison B s t U) : BaseMap U B (.single s) :=
  match r with
  | .whole hs _ e => .single e.context hs
  | .onShape hs _ u _ _ => .member hs u

def right (r : PointComparison B s t U) : BaseMap U B (.single t) :=
  match r with
  | .whole _ ht e => .single e.context ht
  | .onShape _ ht _ v _ => .member ht v

/-- Place a new shape variable before the comparison variable. -/
def under (r : PointComparison B s t U) (ψ : Shape J) :
    Σ V, BaseMap (U.over ψ) V (.ofRen Ren.exchange) ×
      PointComparison (B.over ψ) (s.subst .weaken) (t.subst .weaken) V :=
  match r with
  | .whole hs ht e =>
    let h := BaseMap.enter (B := B) e.context ψ
    ⟨_, .swapOver e.context _ ψ, .whole (hs.subst h.typed) (ht.subst h.typed) (h.holds e)⟩
  | .onShape hs ht u v e =>
    let h := BaseMap.enter (B := B) e.context ψ
    ⟨_, .swapShapes e.context _ ψ, .onShape (hs.subst h.typed) (ht.subst h.typed)
      (h.holdsAt u) (h.holdsAt v) (h.holds e)⟩

def term {Γ : Ctx S (n+1) m} {a : Tm S (n+1) m} {A : Ty S (n+1) m}
    (r : PointComparison B s t U) (d : HasType U Γ a A) :
    TmEq B (Γ.ps (.single s)) (a.ps (.single s)) (a.ps (.single t)) (A.ps (.single s)) :=
  match r with
  | .whole hs ht e => .point hs ht e d
  | .onShape hs ht u v e => .pointOn hs ht u v e d

end PointComparison

def Derivation.compareTermWith {Γ : Ctx S k m} {a : Tm S k m} {A : Ty S k m}
    (d : HasType D Γ a A) (h : BaseMap D U ρ) (r : PointComparison B s t U) :
    TmEq B (Γ.ps (PSub.comp ρ (.single s))) (a.ps (PSub.comp ρ (.single s)))
      (a.ps (PSub.comp ρ (.single t))) (A.ps (PSub.comp ρ (.single s))) := by
  have z := r.term (d.rebase h)
  simp only [Ctx.ps_comp, Tm.ps_comp, Ty.ps_comp] at z
  exact z

@[simp] theorem Judgment.sub_id (z : Judgment S n m) : z.sub Tm.var = z := by
  cases z <;> simp [sub]

def Derivation.changeCtx {Θ : Ctx S n m} {z : Judgment S n m} (d : Derivation B Γ z)
    (h : TypedSubst B Γ Θ Tm.var) : Derivation B Θ z := by
  have a := d.replace h
  rw [Judgment.sub_id] at a
  exact a

def TypedSubst.extendId {Θ : Ctx S n m} {A C : Ty S n m}
    (h : TypedSubst B Γ Θ Tm.var) (f : Derivation B Θ (.ty C)) (e : Derivation B Θ (.te C A)) :
    TypedSubst B (Γ.snoc A) (Θ.snoc C) Tm.var := by
  have a := h.lift (A := A) (.snoc h.target f) (by rw [Ty.sub_id]; exact e)
  rw [TSub.lift_id] at a
  exact a

def PointComparison.points {p : Point S k} (r : PointComparison B s t U) (h : BaseMap D U ρ)
    (e : Typed D.cube p I) : Holds B (.eq (p.subst (PSub.comp ρ (.single s)))
      (p.subst (PSub.comp ρ (.single t)))) := by
  rw [← Point.subst_comp, ← Point.subst_comp]
  cases r with
  | whole hs _ eq | onShape hs _ _ _ eq =>
    exact ⟨eq.context, Deriv.pointCongr (e.subst h.typed) hs eq.proof⟩

mutual
/-- A symbol contains a mixed tuple. Its right instance must be formed
over the left telescope before the congruence rule can apply. -/
def Derivation.compareFitWith {k n m : Nat} {D : Base T k} {B : Base T n} {U : Base T (n+1)}
    {Γ : Ctx S k m} {s t : Point S n} {ρ : PSub S k (n+1)}
    (w : WFContext D Γ) (h : BaseMap D U ρ) (r : PointComparison B s t U) :
    TypedSubst B (Γ.ps (PSub.comp ρ (.single t))) (Γ.ps (PSub.comp ρ (.single s))) Tm.var :=
  match w with
  | .nil _ => ⟨.nil r.left.wf, fun i => Fin.elim0 i⟩
  | .snoc g a =>
    (g.compareFitWith h r).extendId (a.rebase (h.comp r.left)) (a.compareWith h r)
termination_by sizeOf w
decreasing_by all_goals simp <;> omega

/- The map varies during recursion, so the recursive calls are still on
the original subderivations under Π, Σ and extension types. -/
def Derivation.compareWith {k n m : Nat} {D : Base T k} {B : Base T n} {U : Base T (n+1)}
    {Γ : Ctx S k m} {A : Ty S k m} {s t : Point S n} {ρ : PSub S k (n+1)}
    (d : IsType D Γ A) (h : BaseMap D U ρ) (r : PointComparison B s t U) :
    TyEq B (Γ.ps (PSub.comp ρ (.single s))) (A.ps (PSub.comp ρ (.single s)))
      (A.ps (PSub.comp ρ (.single t))) :=
  match d with
  | .unitF w => .tyRefl (.unitF (w.rebase (h.comp r.left)))
  | .symbolF a w p v => by
    let d := Derivation.symbolF a w p v
    let l := d.rebase (h.comp r.left)
    let u := (d.rebase (h.comp r.right)).changeCtx (w.compareFitWith h r)
    refine .symbolEq a l u (.comp (.refl p) (.comp (.refl h) (.point r))) (fun j => ?_)
    have q := (v j).compareTermWith h r
    simp only [inputType, Ty.mixed, Ty.ps_comp] at q
    exact q
  | .pathF f a b => .pathEq (f.compareWith h r)
      (a.compareTermWith h r) (b.compareTermWith h r)
  | .piF a p =>
    .piEq (a.rebase (h.comp r.left)) (a.compareWith h r) (p.compareWith h r)
  | .sigmaF a p =>
    .sigmaEq (a.rebase (h.comp r.left)) (a.compareWith h r) (p.compareWith h r)
  | .extF j w c a => by
    have x := c.compareWith ((h.over _).comp (r.under _).2.1) (r.under _).2.2
    have y := a.compareTermWith ((h.over _).comp (r.under _).2.1) (r.under _).2.2
    simp only [crossed_point, Ctx.weak_lift] at x y
    exact .extEq j (w.rebase (h.comp r.left)) x y

termination_by sizeOf d
decreasing_by all_goals simp <;> omega
end

def Derivation.compareTerm {Γ : Ctx S k m} {a : Tm S k m} {A : Ty S k m}
    (d : HasType D Γ a A) (h : BaseMap D (B.up I) ρ)
    (hs : Typed B.cube s I) (ht : Typed B.cube t I) (e : Holds B (.eq s t)) :
    TmEq B (Γ.ps (PSub.comp ρ (.single s))) (a.ps (PSub.comp ρ (.single s)))
      (a.ps (PSub.comp ρ (.single t))) (A.ps (PSub.comp ρ (.single s))) :=
  d.compareTermWith h (.whole hs ht e)

def Derivation.compareAlong {Γ : Ctx S k m} {A : Ty S k m}
    (d : IsType D Γ A) (h : BaseMap D (B.up I) ρ)
    (hs : Typed B.cube s I) (ht : Typed B.cube t I) (e : Holds B (.eq s t)) :
    TyEq B (Γ.ps (PSub.comp ρ (.single s))) (A.ps (PSub.comp ρ (.single s)))
      (A.ps (PSub.comp ρ (.single t))) :=
  d.compareWith h (.whole hs ht e)

end RSTT.Ordinary
