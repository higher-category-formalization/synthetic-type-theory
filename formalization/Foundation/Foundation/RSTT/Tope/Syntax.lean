import Foundation.RSTT.Cube.Syntax

/-!
# Topes and their formation

RS v5, Figure 2. A tope is syntax over points. In particular, point equality
is a formula, and `disj` and `conj` are logical connectives on formulas.
-/
namespace RSTT

inductive Tope (S : Signature) (n : Nat) where
  | top
  | bot
  | conj (p q : Tope S n)
  | disj (p q : Tope S n)
  | eq (s t : Point S n)
  | rel (r : S.Rel) (s t : Point S n)

/-- The most recent assumption is at the head of the list. -/
abbrev TopeCtx (S : Signature) (n : Nat) := List (Tope S n)

variable {S : Signature} {n : Nat}

inductive Form (Ξ : CubeCtx S n) : Tope S n → Prop where
  | top : Form Ξ .top
  | bot : Form Ξ .bot
  | conj : Form Ξ p → Form Ξ q → Form Ξ (.conj p q)
  | disj : Form Ξ p → Form Ξ q → Form Ξ (.disj p q)
  | eq : Typed Ξ s I → Typed Ξ t I → Form Ξ (.eq s t)
  | rel (r : S.Rel) : Typed Ξ s (.atom (S.domain r)) →
      Typed Ξ t (.atom (S.domain r)) → Form Ξ (.rel r s t)

/-- All declarations refer only to the cube context. -/
def WF (Ξ : CubeCtx S n) (Φ : TopeCtx S n) : Prop := ∀ p ∈ Φ, Form Ξ p

namespace WF
variable {Ξ : CubeCtx S n} {Φ : TopeCtx S n} {p : Tope S n}

theorem nil : WF Ξ [] := by simp [WF]

theorem cons (h : WF Ξ Φ) (hp : Form Ξ p) : WF Ξ (p :: Φ) := by
  intro q mem
  rcases List.mem_cons.mp mem with rfl | m
  · exact hp
  · exact h q m

theorem head (h : WF Ξ (p :: Φ)) : Form Ξ p := h p (by simp)
theorem tail (h : WF Ξ (p :: Φ)) : WF Ξ Φ :=
  fun q m => h q (List.mem_cons_of_mem p m)

theorem single (hp : Form Ξ p) : WF Ξ [p] := nil.cons hp
end WF

/-- A computational witness of a particular occurrence in an assumption list.
Cut can distinguish the discharged slot even when formulas repeat. -/
inductive Slot {α : Type} : List α → α → Type where
  | here : Slot (p :: Φ) p
  | there : Slot Φ p → Slot (q :: Φ) p

namespace Slot
variable {α β : Type} {Φ : List α} {p : α}

theorem mem (i : Slot Φ p) : p ∈ Φ := by
  induction i with
  | here => exact .head _
  | there _ ih => exact .tail _ ih

theorem of_mem (h : p ∈ Φ) : Nonempty (Slot Φ p) := by
  induction h with
  | head => exact ⟨.here⟩
  | tail _ _ ih => obtain ⟨i⟩ := ih; exact ⟨.there i⟩

def map (f : α → β) {Φ : List α} {p : α} : Slot Φ p → Slot (Φ.map f) (f p)
  | .here => .here
  | .there i => .there (i.map f)
end Slot

/-- A schematic sequent in its own cube context. All its inputs must
be derived in the current context when an instance is used. -/
structure Law (S : Signature) where
  arity : Nat
  ctx : CubeCtx S arity
  premises : TopeCtx S arity
  conclusion : Tope S arity
  inputs : WF ctx premises
  output : Form ctx conclusion

/-- Named families of additional rules. A signature by itself has no laws. -/
structure Theory (S : Signature) where
  Rule : Type
  law : Rule → Law S

def Theory.empty (S : Signature) : Theory S := ⟨Empty, Empty.elim⟩

end RSTT
