import Semantics.Graph.Soundness
import Foundation.RSTT.Ordinary.Derived.Diagram

/-!
# From derivations to functions between ordinary Lean types

Take the quotient of each PER on its field. A derivation of an internal
function induces a Lean function on these quotients. Equality of internal
maps gives Lean equality of the induced functions.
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

namespace PER

variable {R Q : Relation M G}

def setoid (r : PER R) : Setoid {x // R x x} where
  r x y := R x.val y.val
  iseqv := ⟨fun x => x.property, fun e => r.symm e, fun h k => r.trans h k⟩

abbrev Carrier (r : PER R) := Quotient r.setoid

def element (r : PER R) {x : Obs M G} (h : R x x) : r.Carrier :=
  Quotient.mk r.setoid ⟨x, h⟩

theorem equal (r : PER R) {x y : Obs M G} {hx : R x x} {hy : R y y} :
    r.element hx = r.element hy ↔ R x y :=
  ⟨fun e => Quotient.exact e, fun e => Quotient.sound e⟩

def applyMap (r : PER R) (q : PER Q) (f : Obs M G → Obs M G)
    (h : ∀ x y, R x y → Q (f x) (f y)) : r.Carrier → q.Carrier :=
  Quotient.lift
    (fun x : {v // R v v} => q.element (h x.val x.val x.property))
    (fun x y e => Quotient.sound (h x.val y.val e))

theorem congr_apply (r : PER R) (q : PER Q) {f g : Obs M G → Obs M G}
    (h : ∀ x y, R x y → Q (f x) (f y))
    (k : ∀ x y, R x y → Q (g x) (g y))
    (e : ∀ x, R x x → Q (f x) (g x)) : r.applyMap q f h = r.applyMap q g k := by
  funext x
  induction x using Quotient.ind with
  | _ x => exact Quotient.sound (e x.val x.property)

theorem carrier_eq {r : PER R} {q : PER Q} (e : R = Q) : r.Carrier = q.Carrier := by
  subst Q
  rfl

end PER

/-- A choice of representative is convenient to evaluate functions
on quotient arguments. Changing representatives preserves the PER. -/
def rep {R : Relation M G} {p : PER R} (v : p.Carrier) : {x // R x x} :=
  choose (Quotient.exists_rep v)

theorem rep_eq {R : Relation M G} {p : PER R} (v : p.Carrier) :
    p.element (rep v).property = v :=
  choose_spec (Quotient.exists_rep v)

/-- At a fixed assignment, a syntactic formation derivation determines
a PER and hence a Lean type. No witness for the context is needed to
evaluate a term at an already valid pair of assignments. -/
abbrev Fiber (h : Good ρ γ γ A) := h.per.Carrier

variable (ok : M.Models T) (w : Valid B Γ ρ γ γ)

/-- Formation along an actual proof tree. -/
theorem formed (ok : M.Models T) (w : Valid B Γ ρ γ γ)
    (t : IsType B Γ A) : Good ρ γ γ A := sound ok t w

def interpret (ok : M.Models T) (w : Valid B Γ ρ γ γ) (t : HasType B Γ a A) :
    Fiber (formed ok w t.regular.out) :=
  (formed ok w t.regular.out).per.element (sound ok t w).2

/-- The choice of proof tree, including intermediate application types
and conversion paths, cannot change the interpreted element. -/
theorem independent (t u : HasType B Γ a A) : interpret ok w t = interpret ok w u := rfl

theorem convert (ok : M.Models T) (w : Valid B Γ ρ γ γ) (r : TyEq B Γ A D)
    (h : Good ρ γ γ A) (k : Good ρ γ γ D) : Fiber h = Fiber k :=
  PER.carrier_eq (sound ok r w).2.2

theorem agreement (t : HasType B Γ a A) (u : HasType B Γ b A) (e : TmEq B Γ a b A) :
    interpret ok w t = interpret ok w u :=
  Quotient.sound (sound ok e w).2

theorem rel_arrow {f g : Obs M G} :
    rel ρ γ (.arrow A D) f g ↔
    ∀ x y, rel ρ γ A x y → rel ρ γ D (app f x) (app g y) := by
  simp only [Ty.arrow, rel, rel_sub]
  rfl

/-- The external function obtained from the object-language function. -/
def read (ok : M.Models T) (w : Valid B Γ ρ γ γ)
    (s : IsType B Γ A) (t : IsType B Γ D) (f : HasType B Γ a (.arrow A D)) :
    Fiber (formed ok w s) → Fiber (formed ok w t) :=
  (formed ok w s).per.applyMap (formed ok w t).per (app (term ρ γ a))
    (rel_arrow.mp (sound ok f w).2)

theorem read_eq (s : IsType B Γ A) (t : IsType B Γ D)
    (f : HasType B Γ a (.arrow A D)) (g : HasType B Γ b (.arrow A D))
    (e : TmEq B Γ a b (.arrow A D)) : read ok w s t f = read ok w s t g :=
  PER.congr_apply _ _ _ _ (fun x => rel_arrow.mp (sound ok e w).2 x x)

theorem compose (ρ : M.Env n) (γ : Store M G m) (x : Obs M G) (b a : Tm S n m) :
    app (term ρ γ (.compose b a)) x = app (term ρ γ b) (app (term ρ γ a) x) := by
  rw [Tm.compose, beta]
  simp only [term, term_sub]
  rfl

theorem identity (ρ : M.Env n) (γ : Store M G m) (x : Obs M G) :
    app (term ρ γ .identity) x = x := beta ρ γ (.var 0) x

/-- Transfer any judgmental retract, using both internal maps and the
internal equation. The quotient represents nested functions as well. -/
theorem retraction (s : IsType B Γ A) (t : IsType B Γ D) (r : JudgmentalRetract B Γ A D a b)
    (x : Fiber (formed ok w s)) :
    read ok w t s r.retraction (read ok w s t r.inclusion x) = x := by
  induction x using Quotient.ind with
  | _ x =>
    have e := rel_arrow.mp (sound ok r.equation w).2 x.val x.val x.property
    rw [compose, identity] at e
    exact Quotient.sound e

theorem inverse (s : IsType B Γ A) (t : IsType B Γ D) (r : JudgmentalIso B Γ A D a b) :
    (∀ x, read ok w t s r.backward (read ok w s t r.forward x) = x) ∧
    (∀ y, read ok w s t r.forward (read ok w t s r.backward y) = y) :=
  ⟨retraction ok w s t ⟨r.forward, r.backward, r.left⟩,
    retraction ok w t s ⟨r.backward, r.forward, r.right⟩⟩

end
end RSTT.Semantics.Graph
