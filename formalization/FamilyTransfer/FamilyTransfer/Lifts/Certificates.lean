import FamilyTransfer.Lifts.Lifting
import FamilyTransfer.Typed.Restriction

/-!
# Evaluating Foundation syntax at the endpoints

The typed fragment of SimplicialModels contains ordinary abstraction,
shape diagrams and evaluation. Here it computes both projections of a
line in an arbitrary environment. The endpoint equations specialize to
the underlying line of a dependent extension term.
-/
namespace RSTT.Simplicial.Families.Covariant
open Transfer Transfer.Double Transfer.Geometric

universe a e w r
variable {A : Double.{a}} {E : Double.{e}} {W : Double.{w}} {V : Double.{r}}
  {p : Hom E A} {x y : Hom W A} {f : Directed x y} {u : Sec p x} {v : Sec p y}

namespace Certificate
open Ordinary

variable {m n : Nat} {B : Base theory.bare n} {G : Profile m}

def endpoint (i : Fin 2) : Point sig n := if i = 0 then zero else Simplicial.one

theorem sorted (i : Fin 2) : Typed B.cube (endpoint i) interval := by
  unfold endpoint
  split
  · exact typedZero
  · exact typedOne

def code (G : Profile m) (w : WF B.cube B.faces) (i : Fin 2) :
    Code B G (.lam (.eval (.var 0) (endpoint i))) (.arr (.diag (simplex 1) .atom) .atom) :=
  .lam (.eval (.var 0) (sorted i) ⟨w,.truth⟩)

noncomputable section

def typed {Γ : Ctx sig n m} {T : Ty sig n m} (i : Fin 2)
    (h : IsType B Γ T) (v : Realizes B Γ T G) :
    HasType B Γ (.lam (.eval (.var 0) (endpoint i))) ((Ty.diagram (simplex 1) T).arrow T) :=
  (code G h.regular.ctx.wf i).typed h v

theorem coords_end (w : WF B.cube B.faces) (i : Fin 2)
    {k l} (z : (points B).level k l) :
    (coordinates (D := simplex 1) (sorted i) ⟨w,.truth⟩).app z =
      Directed.fromLine.app (m := k) (n := l) (constAt i) := by
  apply Subtype.ext
  rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i with rfl|rfl
  · have h : Table.write (constAt (m := k) 0) (1 : Fin 3) = 0 := by
      apply Cut.ext
      intro j
      rw [Table.write_spec]
      change 1 + 1 ≤ 0 + 1 ↔ k + 1 ≤ j.val + 0
      exact iff_of_false (by decide) (Nat.not_le.mpr j.isLt)
    change Interpretation.Val.atom (0 : Fin (k + 2)) = .atom (Table.write (constAt 0) (1 : Fin 3))
    rw [h]
  · have h : Table.write (constAt (m := k) 1) (1 : Fin 3) = Fin.last (k+1) := by
      apply Cut.ext
      intro j
      rw [Table.write_spec]
      change 1 + 1 ≤ 1 + 1 ↔ k + 1 ≤ j.val + (k+1)
      exact iff_of_true (by decide) (Nat.le_add_left _ _)
    change Interpretation.Val.atom (Fin.last (k + 1)) = .atom (Table.write (constAt 1) (1 : Fin 3))
    rw [h]

theorem applies (e : Env E W B G) (w : WF B.cube B.faces) (i : Fin 2)
    (l : Hom W (Double.power (geo (simplex 1)) E)) :
    (code G w i).applyTo e l = (atEnd E i).comp ((Start.lines E).hom.comp l) := by
  erw [code, Code.apply_lam]
  apply Hom.ext
  intro k j z
  exact congrArg (l.app z).app (Prod.ext rfl (coords_end w i (e.pt.app z)))

theorem lift_end (e : Env E W B G) (w : WF B.cube B.faces) (i : Fin 2) (l : Lift f u) :
    (code G w i).applyTo e l.term.map = l.run.comp (pinAt W i) := by
  erw [applies, Lift.term_section]
  exact at_curry _ _

theorem lift_start (e : Env E W B G) (w : WF B.cube B.faces) (l : Lift f u) :
    (code G w 0).applyTo e l.term.map = u.map :=
  (lift_end e w 0 l).trans l.starts

theorem target (e : Env E W B G) (w : WF B.cube B.faces) (s : Strict p)
    (f : Directed x y) (u : Sec p x) :
    (code G w 1).applyTo e (s.lift f u).term.map = (s.lift f u).endpoint.map :=
  lift_end e w 1 _

end
end Certificate
end RSTT.Simplicial.Families.Covariant
