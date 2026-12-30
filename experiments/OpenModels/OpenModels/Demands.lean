import OpenCopy.Graph.Segal

/-!
# The inverse for 5.5 needs a single observation at a time

In a model whose diagrams are functions on points, any horn diagram
extends to the triangle. At points outside the horn, return the value at
a fixed horn vertex. Injectivity ensures uniqueness of this extension.
This argument also applies to finite demands.
-/
namespace RSTT.OpenSemantics.Graph.Segal
open OpenOrdinary Interpretation Simplicial Simplicial.OpenSegal
universe u v
variable {M : Interpretation.{u} sig} {G : Ground.{v}}
  {n m : Nat} {B : Base theory n} {Γ : Ctx sig n m}
  {A : Ty sig n m} {ρ : M.Env n} {γ : Store M G m}

noncomputable section
open Classical

def extendGraph (r : Val M.Carrier → Val M.Carrier) : Obs M G := fun v =>
  ∃ x t, v = .arrow (.one (.atPt (r x) t)) (.left (.left (.atPt x t)))

theorem extendGraph_at (r : Val M.Carrier → Val M.Carrier) (u : Obs M G) (x : Val M.Carrier) :
    atPt (left (left (app (extendGraph r) u))) x = atPt u (r x) := by
  funext t
  apply propext
  constructor
  · rintro ⟨d,⟨z,w,e⟩,h⟩
    cases e
    exact h PUnit.unit
  · intro h
    exact ⟨.one (.atPt (r x) t), ⟨x,t,rfl⟩, fun _ => h⟩

variable (ok : M.Models theory) (ctx : Valid B Γ ρ γ γ) (t : IsType B Γ A)

include ok ctx t in
/-- Injectivity of restriction reflects agreement on the horn at the
level of arbitrary representatives, including varying domains. -/
theorem unique
    (inj : ∀ a b, restrict ok ctx t a = restrict ok ctx t b → a = b)
    (a b : Obs M G) (ha : rel ρ γ (.diagram triangle A) a a)
    (hb : rel ρ γ (.diagram triangle A) b b)
    (h : rel ρ γ (.diagram horn₂₁ A) a b) :
    rel ρ γ (.diagram triangle A) a b := by
  let p := (formed ok ctx t).per
  let f := fun x hx => p.element (rel_diagram.mp ha x hx)
  let g := fun x hx => p.element (rel_diagram.mp hb x hx)
  have e : f = g := inj f g (by
    funext x hx
    exact Quotient.sound (rel_diagram.mp h x hx))
  exact rel_diagram.mpr fun x hx => p.equal.mp (congrFun (congrFun e x) hx)

/-- A semantic `isEquiv` realizer for this particular map. No arbitrary
tables on higher function spaces are used. -/
def fromInjective (inj : ∀ a b, restrict ok ctx t a = restrict ok ctx t b → a = b) :
    Evidence ok ctx t := by
  let z := M.eval ρ (Side.bottom.point zero)
  have hz : M.Contains horn₂₁ z :=
    (ctx.points.atPoint (Side.bottom.typed typedZero) horn₂₁).mp
      (ctx.holds ok (Side.bottom.member t.regular.ctx.wf typedZero))
  let r := fun x : Val M.Carrier => if M.Contains horn₂₁ x then x else z
  have inside : ∀ x, M.Contains horn₂₁ (r x) := by
    intro x
    unfold r
    split
    · assumption
    · exact hz
  have atHorn (a : Obs M G) (x : Val M.Carrier) :
      atPt (app (term ρ γ (.restriction horn₂₁)) a) x = atPt a x := by
    rw [Tm.restriction, beta]
    simp only [Tm.openSection, term, term_ps]
    rfl
  have w : rel ρ γ (restrictionEquiv A) (extendGraph r) (extendGraph r) := by
    let p := ((formed ok ctx t).diagram triangle).per
    let q := ((formed ok ctx t).diagram horn₂₁).per
    apply (rel_equiv p).mpr
    intro a b e
    have eq : rel ρ γ (.diagram triangle A)
        (left (left (app (extendGraph r) a))) (left (left (app (extendGraph r) b))) := by
      apply rel_diagram.mpr
      intro x _
      rw [extendGraph_at, extendGraph_at]
      exact rel_diagram.mp e _ (inside x)
    have same : rel ρ γ (.diagram horn₂₁ A) (left (left (app (extendGraph r) a))) a := by
      apply rel_diagram.mpr
      intro x hx
      rw [extendGraph_at, show r x = x from ite_eq_left hx]
      exact rel_diagram.mp (q.ll e) x hx
    refine ⟨eq, ?_, ?_⟩
    · apply rel_diagram.mpr
      intro x hx
      rw [atHorn]
      exact rel_diagram.mp same x hx
    · intro d hd he
      apply unique ok ctx t inj _ _ (p.ll eq) hd
      apply q.trans same
      apply q.symm
      apply rel_diagram.mpr
      intro x hx
      rw [← atHorn]
      exact rel_diagram.mp he x hx
  exact (formed ok ctx (segalForm t)).per.element
    (rel_arrow.mp (sound ok (theorem55 t).2.typed ctx).2 _ _ w)

def unrestricted (k : Inverse (restrict ok ctx t)) : Evidence ok ctx t :=
  fromInjective ok ctx t fun a b h =>
    (k.left a).symm.trans ((congrArg k.inv h).trans (k.left b))

theorem allDemands :
    Nonempty (Evidence ok ctx t) ↔ Nonempty (Inverse (restrict ok ctx t)) :=
  ⟨fun ⟨s⟩ => ⟨inverse ok ctx t s⟩, fun ⟨k⟩ => ⟨unrestricted ok ctx t k⟩⟩

end
end RSTT.OpenSemantics.Graph.Segal
