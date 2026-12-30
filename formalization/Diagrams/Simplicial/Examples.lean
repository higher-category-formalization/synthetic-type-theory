import Simplicial.Composition

/-!
# A noncommuting example

The one-object category of endomorphisms of Bool has parallel arrows.
Its nerve records more than a preorder. We test the inverse to the
Foundation restriction with a pair whose two orders of composition differ.
-/
namespace RSTT.Simplicial.Transfer.Examples
open Double Cat

def boolEnd : Cat where
  Obj := Unit
  Mor := Bool → Bool
  src _ := ()
  tgt _ := ()
  id _ := fun x => x
  seq f g := fun x => g (f x)
  src_id _ := rfl
  tgt_id _ := rfl
  left _ := rfl
  right _ := rfl
  first _ _ _ := rfl
  last _ _ _ := rfl
  assoc _ _ _ _ _ := rfl

def first : Bool → Bool := fun _ => true
def second : Bool → Bool := Bool.not

theorem distinct : boolEnd.seq first second ≠ boolEnd.seq second first := by
  intro h
  exact Bool.noConfusion (show false = true from congrFun h false)

def act (i j : Fin 3) : Bool → Bool :=
  if i = j then id else if i = 0 then if j = 1 then first else fun _ => false
  else second

def sample : boolEnd.String 2 where
  obj _ := ()
  mor i j _ := act i j
  src _ _ _ := rfl
  tgt _ _ _ := rfl
  id i := by simp only [act, ↓reduceIte]; rfl
  seq i j k h e := funext ((show ∀ i j k : Fin 3, i ≤ j → j ≤ k →
    ∀ b : Bool, act j k (act i j b) = act i k b by decide) i j k h e)

def triangle : (boolEnd.diagrams (shape (simplex 2))).level 0 0 where
  app z := sample.pull (Simplex.decode z.2)
  nat a _ z := congrArg sample.pull (Simplex.decode_nat z.2 a)

def hornInput : (boolEnd.diagrams (shape horn₂₁)).level 0 0 :=
  (rs55 boolEnd.object).app triangle

theorem read_bottom : edge hornInput (pin 0) (.id 0) bottom = first := by
  have e := edge_eq triangle 0 (.id 0) _ (show (0 : Fin 3) ≤ 1 by decide) bottom_eq
  exact e.trans rfl

theorem read_right : edge hornInput (pin 0) (.id 0) Transfer.right = second := by
  have e := edge_eq triangle 0 (.id 0) _ (show (1 : Fin 3) ≤ 2 by decide) right_eq
  exact e.trans rfl

theorem read_diagonal :
    edge (boolEnd.rs55Inverse.inv.app hornInput) (pin 0) (.id 0) diag =
      (show Bool → Bool from fun _ => false) := by
  have e := inverse_diagonal hornInput 0 (.id 0)
  rw [read_bottom, read_right] at e
  exact e

/-- The extra diagonal point of the three-element chain is the edge 0 → 2. -/
theorem middle : (Simplex.encode e02).val = .pair (.atom (1 : Fin 3)) (.atom (1 : Fin 3)) := rfl

theorem outside : ¬ (chain 1).Contains horn₂₁ (Simplex.encode e02).val := by
  intro h
  obtain ⟨k,p,u⟩ := (Faces.inner.test _).mp h
  have a := u 0
  have b := u 1
  exact (show ∀ k : Fin 3, k ≠ 1 → 0 ≠ k → 2 ≠ k → False by decide) k p a b

end RSTT.Simplicial.Transfer.Examples
