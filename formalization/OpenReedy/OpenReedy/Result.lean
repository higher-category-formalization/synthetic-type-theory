import OpenReedy.Legal

/-!
# Semantic judgments over an arbitrary test diagram

Both sides of an equation receive the same name or the same section.
A context also admits a generic environment. This second condition is
used when reindexing a whole dependent telescope.
-/
namespace RSTT.Simplicial.Split.Open
open Ordinary Transfer Transfer.Double Families Geometry
open Tagged (Elem)
noncomputable section
universe u

variable {L : Profile} {t : Table.{u} L}
  {n m k l : Nat} {B : Stage n} {U : Stage k} {X W : Double.{u}}
  {e : Env B m X} {e' : Env U l W} {ρ : PSub sig n k} {σ : TSub sig k m l}
  {g : Hom W X} {I : Cube sig}
  {Γ : Ctx sig n m} {A C : Ty sig n m} {a b : Tm sig n m} {T : FamilyAt X}
  {D : Base (language L) n}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

def Reads (t : Table.{u} L) (e : Env B m X) (a : Tm sig n m) (A : Ty sig n m) :=
  ∃ T : FamilyAt X, Named (@t) e A T ∧ ∃ s : T.Value, Eval (@t) e a (T.elem s)

def Agrees (t : Table.{u} L) (e : Env B m X) (a b : Tm sig n m) (A : Ty sig n m) :=
  ∃ T : FamilyAt X, Named (@t) e A T ∧ ∃ s : T.Value,
    Eval (@t) e a (T.elem s) ∧ Eval (@t) e b (T.elem s)

def Shares (t : Table.{u} L) (e : Env B m X) (A C : Ty sig n m) :=
  ∃ T : FamilyAt X, Named (@t) e A T ∧ Named (@t) e C T

def At (t : Table.{u} L) (e : Env B m X) : Judgment sig n m → Prop
  | .ctx => True
  | .ty A => ∃ T, Named (@t) e A T
  | .te A C => Shares (@t) e A C
  | .tm a A => Reads (@t) e a A
  | .eq a b A => Agrees (@t) e a b A

def ValidAt (t : Table.{u} L) (D : Base (language L) n) (Γ : Ctx sig n m)
    (z : Judgment sig n m) :=
  ∀ {X : Double.{u}} {e : Env (stage D) m X}, Legal (@t) Γ e → At (@t) e z

def Result (t : Table.{u} L) (D : Base (language L) n) (Γ : Ctx sig n m)
    (z : Judgment sig n m) :=
  Available (@t) (stage D) Γ ∧ ValidAt (@t) D Γ z

theorem Reads.atName {H : Language sig} {U : Base H n} (x : Reads (@t) e a A)
    (h : WF B.cube B.faces) (d : IsType U Γ A) (f : Named (@t) e A T) :
    ∃ s : T.Value, Eval (@t) e a (T.elem s) := by
  obtain ⟨Z,p,z⟩ := x
  cases p.agree f h d
  exact z

theorem Agrees.atName {H : Language sig} {U : Base H n} (x : Agrees (@t) e a b A)
    (h : WF B.cube B.faces) (d : IsType U Γ A) (f : Named (@t) e A T) :
    ∃ s : T.Value, Eval (@t) e a (T.elem s) ∧ Eval (@t) e b (T.elem s) := by
  obtain ⟨Z,p,z⟩ := x
  cases p.agree f h d
  exact z

theorem Reads.ofEval {v : Elem X} (p : Named (@t) e A v.type) (x : Eval (@t) e a v) :
    Reads (@t) e a A := ⟨_,p,⟨v.point,rfl⟩,x⟩

theorem Agrees.ofEval {v : Elem X} (p : Named (@t) e A v.type) (x : Eval (@t) e a v)
    (y : Eval (@t) e b v) : Agrees (@t) e a b A := ⟨_,p,⟨v.point,rfl⟩,x,y⟩

theorem Named.atElem (p : Named (@t) e A T) (s : T.Value) :
    Named (@t) e A (T.elem s).type := by rw [T.elem_type]; exact p

end
end RSTT.Simplicial.Split.Open
