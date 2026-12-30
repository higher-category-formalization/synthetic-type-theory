import OpenModels.Comparison
import OpenCopy.Ordinary.Combined

/-!
# Mixed substitutions on actual dependent assignments

The source context can contain open displays and arbitrary later
dependencies. The action on points is contravariant. The terms in a
simultaneous substitution already have the target point scope.
-/
namespace RSTT.OpenSemantics.Graph
open OpenOrdinary Interpretation
universe u v w
variable {S : Signature} {T : Theory S} {M : Interpretation.{u} S} {G : Ground.{v}}
  {n m k l j r : Nat} {B : Base T n} {Γ : Ctx S n m} {D : Base T k} {Θ : Ctx S k l}
  {τ : M.Env k} {α β : Store M G l} {σ : Subst S n m k l} {A : Ty S n m} {a : Tm S n m}

noncomputable section

theorem fits_tuple (ok : M.Models T) {Δ : Ctx S k m} {f : TSub S k m l}
    (h : TypedSubst D Δ Θ f) (w : Valid D Θ τ α β) :
    Fits τ (pullTerms τ α f) (pullTerms τ β f) Δ := by
  induction Δ with
  | nil => trivial
  | snoc Δ X ih =>
    have t := sound ok h.head w
    simp only [Result, good_sub, rel_sub] at t
    exact ⟨ih h.tail, t⟩

theorem valid_pull (ok : M.Models T) (h : Subst.Typed B Γ D Θ σ) (w : Valid D Θ τ α β) :
    Valid B Γ (M.pull τ σ.points) (pullTerms τ α σ.terms) (pullTerms τ β σ.terms) := by
  refine ⟨w.points.pull h.base.typed, ?_, ?_⟩
  · intro p hp
    obtain ⟨idx⟩ := Slot.of_mem hp
    exact (M.test_subst _ _ _).mp (w.holds ok (h.base.faces p idx))
  · rw [← fits_ps]
    exact fits_tuple ok h.terms w

/-- A pair of assignments in the interpreted context. -/
structure State (M : Interpretation S) (G : Ground) (B : Base T n) (Γ : Ctx S n m) where
  points : M.Env n
  ordinary : Store M G m
  valid : Valid B Γ points ordinary ordinary

namespace State
variable (ok : M.Models T) (s : State M G D Θ)

def pull (h : Subst.Typed B Γ D Θ σ) : State M G B Γ where
  points := M.pull s.points σ.points
  ordinary := pullTerms s.points s.ordinary σ.terms
  valid := valid_pull ok h s.valid

theorem pull_id (w : WFContext D Θ) : s.pull ok (.id w) = s := rfl

theorem pull_comp {E : Base T j} {Ω : Ctx S j r} {f : Subst S j r n m}
    (h : Subst.Typed B Γ D Θ σ) (g : Subst.Typed E Ω B Γ f) :
    (s.pull ok h).pull ok g = s.pull ok (g.comp h) := by
  have x : M.pull (M.pull s.points σ.points) f.points =
      M.pull s.points (f.comp σ).points :=
    funext fun i => (M.eval_subst _ _ (f.points i)).symm
  have y : pullTerms (M.pull s.points σ.points) (pullTerms s.points s.ordinary σ.terms) f.terms =
      pullTerms s.points s.ordinary (f.comp σ).terms := by
    funext i
    simp only [pullTerms, Subst.comp, TSub.comp, TSub.ps, term_sub, term_ps]
  simp only [pull, x, y]

/-- Equality of relation-valued families at the reindexed parameter,
including the case of nontrivial terms inside Y(a). -/
theorem rel_pull (h : Subst.Typed B Γ D Θ σ) (A : Ty S n m) :
    rel s.points s.ordinary ((A.ps σ.points).sub σ.terms) =
      rel (s.pull ok h).points (s.pull ok h).ordinary A := by
  rw [rel_sub, rel_ps]
  rfl

theorem term_pull (h : Subst.Typed B Γ D Θ σ) (a : Tm S n m) :
    term s.points s.ordinary ((a.ps σ.points).sub σ.terms) =
      term (s.pull ok h).points (s.pull ok h).ordinary a := by
  rw [term_sub, term_ps]
  rfl

theorem fiber_pull (h : Subst.Typed B Γ D Θ σ) (t : IsType B Γ A) :
    Fiber (formed ok s.valid (A := (A.ps σ.points).sub σ.terms) (t.reindex h)) =
      Fiber (formed ok (s.pull ok h).valid t) :=
  PER.carrier_eq (s.rel_pull ok h A)

private theorem class_heq {R Q : Relation M G} {x y : Obs M G} (r : PER R) (q : PER Q)
    (d : R x x) (e : Q y y) (same : R = Q) (value : x = y) :
    HEq (r.element d) (q.element e) := by
  subst Q y
  rfl

theorem interpret_pull (h : Subst.Typed B Γ D Θ σ) (d : HasType B Γ a A) :
    HEq (interpret ok s.valid (a := (a.ps σ.points).sub σ.terms)
        (A := (A.ps σ.points).sub σ.terms) (d.reindex h))
      (interpret ok (s.pull ok h).valid d) :=
  class_heq _ _ _ _ (s.rel_pull ok h A) (s.term_pull ok h a)

end State
end
end RSTT.OpenSemantics.Graph
