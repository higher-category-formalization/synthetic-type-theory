import Diagrams.Geometry.Points
import Foundation.RSTT.Ordinary.Derived.Diagram

/-!
# Face-dependent evaluation

Two point expressions may land in the shape only on their respective
faces. Their induced coordinates glue if the expressions agree on the
overlap. A restriction can add membership in the other face.
-/
namespace RSTT.Simplicial.Families
open Ordinary Transfer Transfer.Double Interpretation

variable {n m : Nat} {B : Base theory.bare n} {I : Cube sig} {D : Shape I}
  {s t : Point sig n} {p q : Tope sig n}

/-- Evidence for evaluating one diagram at two points. -/
structure Guards (B : Base theory.bare n) (D : Shape I) (p q : Tope sig n) (s t : Point sig n) where
  cover : Holds B (.disj p q)
  sortL : Typed B.cube s I
  sortR : Typed B.cube t I
  left : Holds (B.add p) (D.atPoint s)
  right : Holds (B.add q) (D.atPoint t)
  agree : Holds (B.add (.conj p q)) (.eq s t)

namespace Guards

private def add {k l : Nat} (z : (points B).level k l)
    (h : (chain k).test z.val p) : (points (B.add p)).level k l :=
  ⟨z.val,z.property.1,by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | m
    · exact h
    · exact z.property.2 _ m⟩

variable (e : Guards B D p q s t)

def typed {Γ : Ctx sig n m} {f : Tm sig n m} {A : Ty sig n m}
    (a0 : IsType B Γ A) (u : HasType B Γ f (.diagram D A)) :
    HasType B Γ (.glue p q (.eval f s) (.eval f t)) A := by
  let w := u.regular.ctx
  let l := u.addHyp w (leftForm e.cover)
  let r := u.addHyp w (rightForm e.cover)
  let c := u.addHyp w (overlapForm e.cover)
  have h := e.agree.context
  have z : Holds (B.add (.conj p q)) (.conj p q) := bySlot h .here
  have a : Holds (B.add (.conj p q)) (D.atPoint s) :=
    ⟨h,e.left.proof.bind fun _ i f => by
      cases i with
      | here => exact z.proof.left
      | there j => exact .hyp (.there j) f⟩
  have b : Holds (B.add (.conj p q)) (D.atPoint t) :=
    ⟨h,e.right.proof.bind fun _ i f => by
      cases i with
      | here => exact z.proof.right
      | there j => exact .hyp (.there j) f⟩
  have y := Diagram.eval l e.sortL e.left
  exact .glue e.cover a0 y (Diagram.eval r e.sortR e.right)
    (Diagram.evalEq c e.sortL e.sortR a b e.agree)

variable {k l : Nat} (z : (points B).level k l)
private def valEq {α : Type} [DecidableEq α] : DecidableEq (Val α)
  | .unit, .unit => isTrue rfl
  | .atom a, .atom b =>
    if h : a = b then isTrue (congrArg Val.atom h) else isFalse (fun e => h (Val.atom.inj e))
  | .pair a b, .pair c d =>
    match valEq a c, valEq b d with
    | isTrue e, isTrue h => isTrue (congr (congrArg Val.pair e) h)
    | isFalse e,_ => isFalse (fun h => e (Val.pair.inj h).1)
    | _,isFalse e => isFalse (fun h => e (Val.pair.inj h).2)
  | .unit, .atom _ | .unit, .pair _ _ | .atom _, .unit | .atom _, .pair _ _
  | .pair _ _, .unit | .pair _ _, .atom _ => isFalse (fun e => nomatch e)

/-- The action on a disjunction is computed using the left test in this
particular finite chain. No decision procedure for derivability is assumed. -/
@[instance_reducible] private def decideAt {m : Nat} (ρ : (chain k).Env m) :
    (p : Tope sig m) → Decidable ((chain k).test ρ p)
  | .top => isTrue trivial
  | .bot => isFalse id
  | .eq s t => valEq (α := Fin (k+2)) ((chain k).eval ρ s) ((chain k).eval ρ t)
  | .conj p q => @instDecidableAnd _ _ (decideAt ρ p) (decideAt ρ q)
  | .disj p q => @instDecidableOr _ _ (decideAt ρ p) (decideAt ρ q)
  | .rel _ s t => by
    rw [test]
    generalize (chain k).eval ρ s = a
    generalize (chain k).eval ρ t = b
    cases a <;> cases b <;> first | exact isFalse id | exact Fin.decLe _ _

attribute [local instance] decideAt

def choose : (geo D).level k l := by
  exact if h : (chain k).test z.val p then
    (coordinates (B := B.add p) e.sortL e.left).app (add z h)
  else (coordinates (B := B.add q) e.sortR e.right).app (add z (Or.resolve_left (trueAt z e.cover) h))

theorem choose_left (h : (chain k).test z.val p) :
    (e.choose z).val = (chain k).eval z.val s := by rw [choose, dite_eq_left h]; rfl

theorem choose_right (h : (chain k).test z.val q) :
    (e.choose z).val = (chain k).eval z.val t := by
  by_cases b : (chain k).test z.val p
  · rw [e.choose_left z b]
    exact trueAt (add (p := .conj p q) z ⟨b,h⟩) e.agree
  · rw [choose,dite_eq_right b]; rfl

def map : Hom (points B) (geo D) where
  app z := e.choose z
  nat a _ z := by
    apply Subtype.ext
    change _ = shift a (e.choose z).val
    have f : (chain _).test z.val p ∨ (chain _).test z.val q := trueAt z e.cover
    rcases f with h | h
    · rw [e.choose_left _ (shift_test a _ _ h), e.choose_left _ h]
      exact (shift_eval a _ _).symm
    · rw [e.choose_right _ (shift_test a _ _ h), e.choose_right _ h]
      exact (shift_eval a _ _).symm

end Guards
end RSTT.Simplicial.Families
