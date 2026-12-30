import OpenModels.Reindex
import OpenCopy.Simplicial.Segal.Products

/-!
# Ordinary weak function extensionality in the graph models

A section of contractions suffices, even with finite demands. This
realizer complements the one for RS 4.6 on extension types.
-/
namespace RSTT.OpenSemantics.Graph
open OpenOrdinary Interpretation
open Relative (push)
universe u v
variable {S : Signature} {M : Interpretation.{u} S} {G : Ground.{v}}
  {n m l k : Nat} {ρ : M.Env n} {γ : Store M G m} {A : Ty S n m} {P : Ty S n (m+1)}

noncomputable section
/-- Convert an argument's observation of a center to an observation of
the selected function at that same demand. -/
def ordinaryCenters : Obs M G := fun token =>
  ∃ d t, token = .arrow (.one (.arrow d (.left t))) (.left (.arrow d t))

theorem ordinaryCenters_at (u x : Obs M G) :
    app (left (app ordinaryCenters u)) x = left (app u x) := by
  funext t
  apply propext
  constructor
  · rintro ⟨d,⟨k,⟨d',t',h⟩,test⟩,e⟩
    cases h
    exact ⟨d, test PUnit.unit, e⟩
  · rintro ⟨d,v,e⟩
    exact ⟨d, ⟨.one (.arrow d (.left t)), ⟨d,t,rfl⟩, fun _ => v⟩, e⟩

/-- One graph realizes the schema for all formed ordinary products.
The input condition is exactly the internal Π of contractions. -/
theorem weak_realizer (h : Good ρ γ γ (.pi A P)) :
    rel ρ γ (A.weakFunext P) ordinaryCenters ordinaryCenters := by
  apply rel_arrow.mpr
  intro u v t
  apply rel_contr.mpr
  constructor
  · intro x y r
    rw [ordinaryCenters_at, ordinaryCenters_at]
    exact (rel_contr.mp (t x y r)).1
  · intro f g e x y r
    rw [ordinaryCenters_at]
    let s := h.1.per.ll r
    have e' := e y y (h.1.per.rr r)
    rw [← (h.2 x y r).same] at e'
    exact (rel_contr.mp (t x x s)).2 _ _ e'

def weakWitness {T : Theory S} {B : Base T n} {Γ : Ctx S n m} (ok : M.Models T)
    (w : Valid B Γ ρ γ γ) (s : IsType B Γ A) (t : IsType B (Γ.snoc A) P) :
    Fiber (formed ok w t.weakFunext) :=
  (formed ok w t.weakFunext).per.element (weak_realizer (formed ok w (.piF s t)))

/-- The chosen raw realizer is independent of environments and remains
valid in the substituted type. -/
theorem weak_pull {T : Theory S} {B : Base T n} {Γ : Ctx S n m}
    {D : Base T k} {Θ : Ctx S k l} {σ : Subst S n m k l}
    (ok : M.Models T) (s : State M G D Θ) (f : Subst.Typed B Γ D Θ σ)
    (a : IsType B Γ A) (p : IsType B (Γ.snoc A) P) :
    rel s.points s.ordinary (((A.weakFunext P).ps σ.points).sub σ.terms)
      ordinaryCenters ordinaryCenters := by
  rw [s.rel_pull ok f]
  exact weak_realizer (formed ok (s.pull ok f).valid (.piF a p))

end
end RSTT.OpenSemantics.Graph
