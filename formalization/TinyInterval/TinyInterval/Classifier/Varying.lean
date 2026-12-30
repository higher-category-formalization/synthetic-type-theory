import TinyInterval.Classifier.Categories

/-! Coherently varying input edges over a triangle. -/

universe u v w t

namespace TinyInterval

open Cell

namespace Cell

/-- For a base triangle use (s,r,t) ↦ (r ∨ t,s ∧ t).
The variables s,r parametrize a square of input edges in t. -/
def vary (P : Cell) : Hom P.next.next.next P.next.next where
  cube x := ((x.1.1.1, x.1.2 || x.2), x.1.1.2 && x.2)
  simplex := id
  cube_mono h := by
    refine ⟨⟨h.1.1.1, ?_⟩, ?_⟩
    · rw [Bool.or_eq_true, Bool.or_eq_true]
      exact Or.imp h.1.2 h.2
    · rw [Bool.and_eq_true, Bool.and_eq_true]
      exact And.imp h.1.1.2 h.2
  simplex_mono h := h

/-- Projection of the parameter square onto r. -/
def initial (P : Cell) : Hom P.next.next P.next := lift (drop P)

def corner (P : Cell) (s r : Bool) : Hom P P.next.next :=
  endpoint P s ≫ endpoint P.next r

theorem vary_source (P : Cell) :
    endpoint P.next.next false ≫ vary P = initial P ≫ bottom P := by
  apply Hom.ext
  · intro x
    change ((x.1.1, x.2 || false), x.1.2 && false) = ((x.1.1, x.2), false)
    simp
  · intro i
    rfl

theorem vary_target (P : Cell) :
    endpoint P.next.next true ≫ vary P = drop P.next ≫ far P := by
  apply Hom.ext
  · intro x
    change ((x.1.1, x.2 || true), x.1.2 && true) = ((x.1.1, true), x.1.2)
    simp
  · intro i
    rfl

theorem vary_00 (P : Cell) : lift (corner P false false) ≫ vary P = bottom P := rfl
theorem vary_10 (P : Cell) : lift (corner P true false) ≫ vary P = diagonal P := rfl
theorem vary_11 (P : Cell) : lift (corner P true true) ≫ vary P = far P := rfl
theorem vary_01 (P : Cell) :
    lift (corner P false true) ≫ vary P = drop P ≫ endpoint P true ≫ bottom P := rfl

end Cell

namespace Classifier

variable {X : Space.{u}} {U : Space.{v}} {E : Space.{w}}

/-- Local lifts over the square of varying inputs. All four restrictions
are local lifts with the prescribed sources. The (0,0) edge recovers l.
The (0,1) lift lies over the identity of the middle vertex. -/
theorem Selected.square {p : Map E U} {A : Map X U}
    (sel : Selected p (locally p) A) (P : Cell) (σ : X.obj P.next.next)
    (l : E.obj P.next) (base : p.app _ l = A.app _ (X.res (bottom P) σ))
    (loc : (locally p).holds P l) :
    ∃ h : E.obj P.next.next.next,
      Lift p (A.app _ (X.res (vary P) σ)) (E.res (initial P) l) h ∧
      (locally p).holds P.next.next h ∧
      E.res (lift (corner P false false)) h = l ∧
      (∀ s r, Lift p (A.app _ (X.res (lift (corner P s r) ≫ vary P) σ))
        (E.res (endpoint P r) l) (E.res (lift (corner P s r)) h) ∧
          (locally p).holds P (E.res (lift (corner P s r)) h)) ∧
      p.app _ (E.res (endpoint P.next.next true) h) =
        A.app _ (X.res (drop P.next ≫ far P) σ) := by
  have origin : p.app _ (E.res (initial P) l) =
      U.res (endpoint P.next.next false) (A.app _ (X.res (vary P) σ)) := by
    rw [p.natural, base, ← A.natural, ← A.natural, X.res_comp, X.res_comp, vary_source]
  obtain ⟨h, ⟨hh, hh'⟩, _⟩ := sel P.next.next (X.res (vary P) σ) (E.res (initial P) l) origin
  have all (s r) : Lift p (A.app _ (X.res (lift (corner P s r) ≫ vary P) σ))
        (E.res (endpoint P r) l) (E.res (lift (corner P s r)) h) ∧
          (locally p).holds P (E.res (lift (corner P s r)) h) := by
    have t := restrictLift p (corner P s r) hh
    rw [← A.natural, X.res_comp, E.res_comp] at t
    exact ⟨t, (locally p).restrict (corner P s r) hh'⟩
  refine ⟨h, hh, hh', ?_, all, ?_⟩
  · have e : p.app _ (E.res (endpoint P false) l) =
        U.res (endpoint P false) (A.app _ (X.res (bottom P) σ)) := by rw [p.natural, base]
    exact (sel P (X.res (bottom P) σ) _ e).eq (all false false) ⟨⟨base, rfl⟩, loc⟩
  · rw [p.natural, hh.1, ← A.natural, X.res_comp, vary_target]

end Classifier

end TinyInterval
