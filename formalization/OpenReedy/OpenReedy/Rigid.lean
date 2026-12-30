import OpenReedy.Names
import OpenReedy.Inversion
import Foundation.Semantics.Descent.Congruence

/-!
# Rigid readings determine their result family

No input family is fixed in this comparison. The J annotation contains
both the ordinary domain and the motive in the two-variable context.
For an application the function determines the domain in which its
argument must be compared.
-/
namespace RSTT.Simplicial.Split.Open
open Ordinary Transfer Transfer.Double Families Geometry
open Tagged (Elem)
noncomputable section
universe u

open Descent Descent.Access
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {L : Profile} {t : Table.{u} L}
  {n m k l : Nat} {B : Stage n} {U : Stage k} {X W : Double.{u}}
  {e : Env B m X} {e' : Env U l W} {ρ : PSub sig n k} {σ : TSub sig k m l}
  {g : Hom W X} {I : Cube sig}

def Fixed (t : Table.{u} L) (z : Closed sig) : Prop :=
  ∀ {n m : Nat} {B : Stage n} {X : Double.{u}} {e : Env B m X}
    {a : Tm sig n m} {v w : Elem X}, WF B.cube B.faces → close a = z →
    Rigid a → Eval (@t) e a v → Eval (@t) e a w → v = w

theorem Contents.dom {A : Ty sig n m} {P} (h : Contents (@t) (.pi A P)) : Contents (@t) A :=
  fun q => h (.dom q)

theorem Contents.cod {A : Ty sig n m} {P} (h : Contents (@t) (.pi A P)) : Contents (@t) P :=
  fun q => h (.cod (by rw [closed_bind]; exact q))

theorem Eval.fixed {a : Tm sig n m} {v w : Elem X} (h : WF B.cube B.faces)
    (r : Rigid a) (x : Eval (@t) e a v) (y : Eval (@t) e a w)
    (j : ∀ {z}, Child (close a) z → Fixed (@t) z)
    (d : ∀ {z}, Child (close a) z → Determined (@t) z) : v = w := by
  cases r with
  | var => cases x; cases y; rfl
  | unit => cases x; cases y; rfl
  | j _ baseCase =>
    cases x with
    | @elim _ _ _ _ _ A a P u v C s f e₀ k b =>
      generalize hp : Tm.j (Ty.jType A a P) baseCase = term at y
      cases y with
      | elim g e₁ l c =>
        simp only [Tm.j.injEq, Ty.jType, Ty.pi.injEq, Ty.path.injEq] at hp
        rcases hp with ⟨⟨rfl, ⟨_, he, _⟩, rfl⟩, rfl⟩
        have q := congrArg (fun t => Tm.sub (TSub.one .unit) t) he
        rw [Coordinates.cancelTm, Coordinates.cancelTm] at q
        cases q
        have all : Contents (@t) (A.jType a P) := fun z => d (.annotation z)
        cases d (centerChild P) h rfl e₀ e₁ (f.unique g h (Contents.dom all))
        cases k.unique l h (Contents.cod (Contents.cod all))
        cases Determined.values (d .baseJ) h rfl b c
        rfl
      | _ => cases hp
  | app u =>
    cases x with
    | app f z =>
      cases y with
      | app g s =>
        have q := j .appL h rfl u f g
        obtain ⟨rfl,p⟩ := Tagged.Ty.pi_inj (elem_family q)
        obtain rfl := eq_of_heq p
        cases Tagged.Ty.elem_inj q
        cases Determined.values (d .appR) h rfl z s
        rfl
  | fst u =>
    cases x with
    | fst f =>
      cases y with
      | fst g =>
        have q := j .fst h rfl u f g
        obtain ⟨rfl,p⟩ := Tagged.Ty.sigma_inj (elem_family q)
        obtain rfl := eq_of_heq p
        cases Tagged.Ty.elem_inj q
        rfl
  | snd u =>
    cases x with
    | snd f =>
      cases y with
      | snd g =>
        have q := j .snd h rfl u f g
        obtain ⟨rfl,p⟩ := Tagged.Ty.sigma_inj (elem_family q)
        obtain rfl := eq_of_heq p
        cases Tagged.Ty.elem_inj q
        rfl
  | eval u =>
    cases x with
    | eval i _ _ f =>
      cases y with
      | eval k _ _ g =>
        have q := j .eval h rfl u f g
        have b := elem_family q
        obtain ⟨rfl,l,r⟩ := extension_shapes b
        obtain rfl := eq_of_heq l
        obtain rfl := eq_of_heq r
        obtain ⟨rfl,p⟩ := Tagged.Ty.extension_inj b
        obtain rfl := eq_of_heq p
        cases Tagged.Ty.elem_inj q
        rfl
end
end RSTT.Simplicial.Split.Open
