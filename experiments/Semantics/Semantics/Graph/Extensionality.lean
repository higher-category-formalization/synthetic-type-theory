import Semantics.Graph.Carrier
import Foundation.RSTT.Ordinary.Derived.Identity.Internal

/-!
# Relative extensionality and the induced map on quotients

The graph realizing 4.6 requires one observation at a time. A realizer
of isEquiv supplies a two-sided inverse on PER quotients. Applying the
interpretation of the internal 4.8(i) proof to the 4.6 graph therefore
exhibits an actual inverse to the interpretation of (4.7).
-/
namespace RSTT.Semantics.Graph
open RSTT.Ordinary RSTT.Interpretation
open Relative (push tail push_tail pull_weaken pull_lift pull_single)
universe u v
variable {S : Signature} {T : Theory S} {M : Interpretation.{u} S} {G : Ground.{v}}
  {n m k l i j : Nat} {I : Cube S}

noncomputable section
open Classical

variable {B : Base T n} {Γ : Ctx S n m} {ρ : M.Env n} {γ δ : Store M G m}
  {A D : Ty S n m} {P Q : Ty S n (m+1)} {z : Judgment S n m}
  {a b c d : Tm S n m}


theorem rel_contr {u v : Obs M G} :
    rel ρ γ A.isContr u v ↔ rel ρ γ A (left u) (left v) ∧
      ∀ x y, rel ρ γ A x y → rel ρ γ A (left u) x := by
  simp only [Ty.isContr, Ty.cone, Ty.fromPoint, rel, rel_sub, term_sub]
  rfl

/-- Read the center at x from the argument's contraction at x. -/
def centers : Obs M G := fun t =>
  ∃ x d, t = .arrow (.one (.atPt x (.left d))) (.left (.atPt x d))

theorem centers_at (u : Obs M G) (x : Val M.Carrier) :
    atPt (left (app centers u)) x = left (atPt u x) := by
  funext t
  apply propext
  constructor
  · rintro ⟨d, ⟨y, b, e⟩, h⟩
    cases e
    exact h PUnit.unit
  · intro h
    exact ⟨.one (.atPt x (.left t)), ⟨x,t,rfl⟩, fun _ => h⟩

variable {φ ψ : Shape I} {X : Ty S (n+1) m} {r : Tm S (n+1) m}

/-- One and the same graph works at every inclusion and family, even
in the empty-domain case. Nothing is chosen from an empty fiber. -/
theorem instance46 (h : Good ρ γ γ (.ext φ ψ X r)) :
    rel ρ γ (Ty.relativeFunext φ ψ X r) centers centers := by
  apply rel_arrow.mpr
  intro u v t
  have q := fun x s => rel_contr.mp (t.1 x s)
  have bd : ∀ x, M.Contains φ x →
      rel (push ρ x) γ X (atPt (left (app centers u)) x) (term (push ρ x) γ r) := by
    intro x p
    rw [centers_at]
    exact (q x (h.1 x p)).2 _ _ (h.2.2 x p)
  apply rel_contr.mpr
  refine ⟨⟨?_, bd⟩, ?_⟩
  · intro x p
    rw [centers_at, centers_at]
    exact (q x p).1
  · intro f g e
    refine ⟨?_, bd⟩
    intro x p
    rw [centers_at]
    exact (q x p).2 _ _ (e.1 x p)

theorem rel_equiv {u v : Obs M G} (p : PER (rel ρ γ A)) :
    rel ρ γ (A.isEquiv D a) u v ↔ ∀ y z, rel ρ γ D y z →
      rel ρ γ A (left (left (app u y))) (left (left (app v z))) ∧
      rel ρ γ D (app (term ρ γ a) (left (left (app u y)))) y ∧
      ∀ x, rel ρ γ A x x → rel ρ γ D (app (term ρ γ a) x) y →
        rel ρ γ A (left (left (app u y))) x := by
  have eq : ∀ y f g, rel ρ (push γ y)
      ((A.sub TSub.shift).fiber (D.sub TSub.shift) (a.sub TSub.shift) (.var 0)) f g ↔
      rel ρ γ A (left f) (left g) ∧ rel ρ γ D (app (term ρ γ a) (left f)) y := by
    intro y f g
    simp only [Ty.fiber, Ty.fiberField, Tm.expand, rel, rel_sub, term_sub, term]
    rfl
  rw [Ty.isEquiv, rel]
  apply Iff.of_eq
  refine forall_congr fun y => forall_congr fun z => forall_congr fun _ => ?_
  apply propext
  simp only [rel_contr, eq]
  constructor
  · rintro ⟨⟨r, s⟩, t⟩
    exact ⟨r, s, fun x h k => (t (pair x x) (pair x x) ⟨h,k⟩).1⟩
  · rintro ⟨r, s, t⟩
    refine ⟨⟨r,s⟩, fun x y h => ⟨?_, s⟩⟩
    exact t (left x) (p.ll h.1) h.2

/-- An inverse for a specific Lean map, retaining which direction is
the interpretation of the original term. -/
structure Inverse {L : Type u} {R : Type v} (f : L → R) where
  inv : R → L
  left : ∀ x, inv (f x) = x
  right : ∀ y, f (inv y) = y

variable (ok : M.Models T) (w : Valid B Γ ρ γ γ)

/-- Externalize internal equivalence data. A witness can also be provided
semantically by applying an interpreted conditional theorem. -/
def inverseOfRealizer (s : IsType B Γ A) (t : IsType B Γ D)
    (f : HasType B Γ a (.arrow A D)) {u : Obs M G} (e : rel ρ γ (A.isEquiv D a) u u) :
    Inverse (read ok w s t f) := by
  let p := (formed ok w s).per
  let q := (formed ok w t).per
  have k := (rel_equiv p).mp e
  let g := fun y => left (left (app u y))
  let back := q.applyMap p g (fun y z h => (k y z h).1)
  refine ⟨back, ?_, ?_⟩
  · intro x
    induction x using Quotient.ind with
    | _ x =>
      let y := app (term ρ γ a) x.val
      have h : rel ρ γ D y y := rel_arrow.mp (sound ok f w).2 _ _ x.property
      exact Quotient.sound ((k y y h).2.2 x.val x.property h)
  · intro y
    induction y using Quotient.ind with
    | _ y => exact Quotient.sound ((k y.val y.val y.property).2.1)

/-- Any internal isEquiv proof gives inverse laws on the quotients. -/
def equivalence (s : IsType B Γ A) (t : IsType B Γ D) (f : HasType B Γ a (.arrow A D))
    (e : Witness B Γ (A.isEquiv D a)) : Inverse (read ok w s t f) :=
  inverseOfRealizer ok w s t f (sound ok e.typed w).2

namespace Happly

variable {f g : Tm S n m} (u : HasType B Γ f (.ext φ ψ X r)) (v : HasType B Γ g (.ext φ ψ X r))

def source : IsType B Γ (.path (.ext φ ψ X r) f g) := .pathF u.regular.out u v

def target : IsType B Γ (Ordinary.Relative.homotopy φ ψ X r f g) := by
  rw [← Ordinary.Relative.family_inst]
  exact (Ordinary.Relative.basedPair u).fiber.instantiate v.regular.ctx v

def evaluate := read ok w (source u v) (target u v) (Ordinary.Relative.happlyTyped u v)

/-- This uses the actual internal proof of 4.8(i), specialized to the
semantic witness of the based-pair instance of 4.6. -/
def iso : Inverse (evaluate ok w u v) := by
  have ax := instance46 (formed ok w (Ordinary.Relative.basedPair u).leftData.form)
  have rule := sound ok (Ordinary.Relative.equivalenceRule u v).typed w
  exact inverseOfRealizer ok w _ _ _ (rel_arrow.mp rule.2 _ _ ax)

end Happly

end
end RSTT.Semantics.Graph
