import Semantics.Graph.Equivalence
import Foundation.RSTT.Segal

/-!
# RS v5 Theorem 5.5 in the graph interpretation

The hypothesis is an element of the interpreted Segal predicate.
Interpreting a syntactic witness supplies one possible input. The
conclusion is an inverse in Lean for restriction between ordinary
function spaces.
-/
namespace RSTT.Semantics.Graph.Segal
open RSTT.Ordinary RSTT.Interpretation RSTT.Simplicial RSTT.Simplicial.Segal

universe u v
variable {M : Interpretation.{u} sig} {G : Ground.{v}}
  {n m : Nat} {B : Base theory n} {Γ : Ctx sig n m}
  {A : Ty sig n m} {ρ : M.Env n} {γ : Store M G m}

noncomputable section

variable (ok : M.Models theory) (w : Valid B Γ ρ γ γ) (t : IsType B Γ A)

abbrev Evidence := Fiber (formed ok w (segalForm t))

/-- External restriction on *all* diagrams in the chosen model. -/
def restrict (v : Points (formed ok w t) triangle) : Points (formed ok w t) horn₂₁ :=
  fun x h => v x (ok.inclusion horn₂₁InSimplex h)

theorem action_eq : action ok w t (stages t).projection.map = restrict ok w t := by
  funext v x p
  let h := formed ok w t
  have e := action_at ok w t (stages t).projection.map v x p
  change rel ρ γ A _ (atPt (app (term ρ γ (.lam (.extLam horn₂₁ (Tm.var 0).openSection)))
    (code h triangle v)) x) at e
  rw [beta] at e
  simp only [Tm.openSection, term, term_ps] at e
  change rel ρ γ A _ (atPt (code h triangle v) x) at e
  rw [code_at h v x (ok.inclusion horn₂₁InSimplex p)] at e
  exact (rep_eq _).symm.trans ((h.per.equal.mpr e).trans (rep_eq _))

/-- Apply the interpreted forward implication to semantic Segal evidence. -/
def inverse (s : Evidence ok w t) : Inverse (restrict ok w t) := by
  have step := sound ok (theorem55 t).1.typed w
  have certificate := rel_arrow.mp step.2 _ _ (rep s).property
  rw [← action_eq]
  exact actionInverse ok w t (stages t).projection.map
    (inverseOfRealizer ok w (Diagram.form triangle t) (Diagram.form horn₂₁ t)
      (stages t).projection.map certificate)

/-- Apply the internal converse. Here an external inverse has to be
representable, which the small-demand comparison supplies. -/
def fromInverse (full : G.finiteOnly = false) (k : Inverse (restrict ok w t)) :
    Evidence ok w t := by
  rw [← action_eq] at k
  let r := inverseOfAction ok w t (stages t).projection.map k
  let q := realizerOfInverse ok w (Diagram.form triangle t) (Diagram.form horn₂₁ t)
    (stages t).projection.map full r
  have step := sound ok (theorem55 t).2.typed w
  exact (formed ok w (segalForm t)).per.element (rel_arrow.mp step.2 _ _ q.property)

theorem criterion (full : G.finiteOnly = false) :
    Nonempty (Evidence ok w t) ↔ Nonempty (Inverse (restrict ok w t)) :=
  ⟨fun ⟨s⟩ => ⟨inverse ok w t s⟩, fun ⟨k⟩ => ⟨fromInverse ok w t full k⟩⟩

/-- If all points of the triangle lie in the horn, the converse of 5.5
gives Segal evidence for every interpreted type in the full model. -/
def ofCover (full : G.finiteOnly = false)
    (c : ∀ x, M.Contains triangle x → M.Contains horn₂₁ x) :
    Evidence ok w t :=
  fromInverse ok w t full ⟨fun v x p => v x (c x p), fun _ => rfl, fun _ => rfl⟩

open Classical in
/-- Conversely an extra point of the triangle forces the values of any
interpreted Segal type in these models to be pairwise equal. -/
theorem collapse (s : Evidence ok w t) (x : Val M.Carrier) (p : M.Contains triangle x)
    (out : ¬ M.Contains horn₂₁ x) (a b : Fiber (formed ok w t)) : a = b := by
  let i := inverse ok w t s
  let f : Points (formed ok w t) triangle := fun _ _ => a
  let g : Points (formed ok w t) triangle := fun y _ => if M.Contains horn₂₁ y then a else b
  have e : restrict ok w t f = restrict ok w t g := by
    funext y q
    exact (ite_eq_left q).symm
  have k := (i.left f).symm.trans ((congrArg i.inv e).trans (i.left g))
  have v := congrFun (congrFun k x) p
  simpa only [f,g,ite_eq_right out] using v

end
end RSTT.Semantics.Graph.Segal
