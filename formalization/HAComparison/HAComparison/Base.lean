import FinLifts.Operation
import HigherAlgebra.Operad.NerveCriterion

/-!
# The two presentations of finite pointed sets

Identify the distinguished input 0 with none. The conjugation on pointed
functions is invertible and sends each coordinate projection to HA's ρ.
-/

open CategoryTheory HigherAlgebra
open HigherAlgebra.FinitePointed (ρ IsInert)

namespace RSTT.HAComparison

open Simplicial.Transfer.FinStar ClassifyingDiagram.FinGeometry FinLifts

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n m k : ℕ}

abbrev ar (n : ℕ) := FinitePointed.obj.{0} n

/-- Nonzero indices correspond to the ordinary elements. -/
def slot (n : ℕ) : V n ≃ Option (ULift.{0} (Fin n)) where
  toFun := Fin.cases none fun i => some ⟨i⟩
  invFun := fun x => x.elim 0 (fun i => i.down.succ)
  left_inv := by intro x; cases x using Fin.cases <;> rfl
  right_inv := by intro x; cases x <;> rfl

/-- The encoded pointed map is conjugate by the two slot bijections. -/
def encode (f : Based n m) : ar n ⟶ ar m where
  toFun x := slot m (f.act ((slot n).symm x))
  map_point := by
    change slot m (f.act 0) = none
    rw [f.fixed]
    rfl

def decode (f : ar n ⟶ ar m) : Based n m where
  act x := (slot m).symm (f.toFun (slot n x))
  fixed := by
    change (slot m).symm (f.toFun none) = 0
    rw [f.map_point]
    rfl

theorem encode_slot (f : Based n m) (x : V n) :
    (encode f).toFun (slot n x) = slot m (f.act x) :=
  congrArg (fun y => slot m (f.act y)) ((slot n).symm_apply_apply x)

@[simp] theorem encode_decode (f : ar n ⟶ ar m) : encode (decode f) = f := by
  apply Pointed.Hom.ext
  funext x
  obtain ⟨y, rfl⟩ := (slot n).surjective x
  rw [encode_slot]
  exact (slot m).apply_symm_apply _

@[simp] theorem decode_encode (f : Based n m) : decode (encode f) = f := by
  apply Based.ext
  intro x
  change (slot m).symm ((encode f).toFun (slot n x)) = _
  rw [encode_slot, Equiv.symm_apply_apply]

theorem encode_injective : Function.Injective (@encode n m) :=
  Function.LeftInverse.injective decode_encode

theorem encode_seq (f : Based n m) (g : Based m k) :
    encode (f.seq g) = encode f ≫ encode g := by
  apply Pointed.Hom.ext
  funext x
  obtain ⟨y, rfl⟩ := (slot n).surjective x
  change (encode _).toFun (slot n y) = (encode g).toFun ((encode f).toFun (slot n y))
  rw [encode_slot, encode_slot, encode_slot]
  rfl

/-- Both functors to finite pointed sets use exactly the old operator categories. -/
def changeBase : ClassifyingDiagram.Pointed.Size ⥤ FinitePointed.{0} where
  obj X := ar X.count
  map f := encode f
  map_id X := by
    apply Pointed.Hom.ext
    funext x
    obtain ⟨y, rfl⟩ := (slot X.count).surjective x
    exact encode_slot (.id _) y
  map_comp f g := encode_seq f g

def operators (q : Prop) (A : Type) [AddCommGroup A] : ListObj q A ⥤ FinitePointed.{0} :=
  FinLifts.forget q A ⋙ changeBase

abbrev projection (q : Prop) (A : Type) [AddCommGroup A] := nerveMap (operators q A)

theorem projection_eq (q : Prop) (A : Type) [AddCommGroup A] :
    projection q A = p q A ≫ nerveMap changeBase := rfl

theorem encode_inert (f : Based n m) : IsInert (encode f) ↔ Inert f := by
  constructor
  · intro h j hj
    cases j using Fin.cases with
    | zero => contradiction
    | succ j =>
      obtain ⟨x, hx, hu⟩ := h ⟨j⟩
      obtain ⟨i, rfl⟩ := (slot n).surjective x
      refine ⟨i, (slot m).injective ((encode_slot f i).symm.trans hx), ?_⟩
      intro y hy
      apply (slot n).injective
      exact hu _ ((encode_slot f y).trans (congrArg (slot m) hy))
  · intro h i
    obtain ⟨x, hx, hu⟩ := h i.down.succ i.down.succ_ne_zero
    refine ⟨slot n x, (encode_slot f x).trans (congrArg (slot m) hx), ?_⟩
    intro y hy
    obtain ⟨j, rfl⟩ := (slot n).surjective y
    exact congrArg (slot n) (hu j ((slot m).injective ((encode_slot f j).symm.trans hy)))

theorem encode_projection (i : Fin n) :
    encode (ClassifyingDiagram.FinGeometry.projection i) = ρ (ar n) ⟨i⟩ := by
  apply Pointed.Hom.ext
  funext x
  obtain ⟨j, rfl⟩ := (slot n).surjective x
  rw [encode_slot, FinitePointed.ρ_toFun]
  change slot 1 (if j = i.succ then 1 else 0) =
    if slot n j = slot n i.succ then some ⟨0⟩ else none
  simp only [Equiv.apply_eq_iff_eq]
  split <;> rfl

end
end RSTT.HAComparison
