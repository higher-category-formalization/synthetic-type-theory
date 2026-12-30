/-!
# What erasing the motive of J hides

A local calculation in the one-object groupoid of permutations.
Its based paths are permutations p. The unique arrow from p to q
acts on the moving endpoint by q ∘ p⁻¹. Two families have the same
fiber at every object, but their transports along those arrows differ.
This file tests the local J operation, without assuming a model of RSTT.
-/

namespace RSTT.Semantics.Motives

universe u
variable {X : Type u}

structure Perm (X : Type u) where
  run : X → X
  undo : X → X
  cancel : ∀ x, undo (run x) = x
  restore : ∀ x, run (undo x) = x

namespace Perm

@[ext] theorem ext {p q : Perm X} (e : ∀ x, p.run x = q.run x) : p = q := by
  have eq : p.undo = q.undo := by
    funext x
    rw [← q.restore x, ← e (q.undo x), p.cancel, e, q.cancel]
  cases p
  cases q
  exact Perm.mk.injEq .. |>.mpr ⟨funext e, eq⟩

def one : Perm X := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def mul (p q : Perm X) : Perm X :=
  ⟨p.run ∘ q.run, q.undo ∘ p.undo,
    fun x => by simp only [Function.comp_apply, p.cancel, q.cancel],
    fun x => by simp only [Function.comp_apply, q.restore, p.restore]⟩

def inv (p : Perm X) : Perm X := ⟨p.undo, p.run, p.restore, p.cancel⟩

/-- Change of the moving endpoint, acting on loops there. -/
def act (p d : Perm X) : Perm X := mul p (mul d p.inv)

theorem act_one (d : Perm X) : act one d = d := ext fun _ => rfl

theorem act_mul (p q d : Perm X) : act (mul p q) d = act p (act q d) :=
  ext fun _ => rfl

theorem step (p q : Perm X) : mul (mul q p.inv) p = q := by
  ext x
  exact congrArg q.run (p.cancel x)

end Perm

open Perm

/-- The fiber throughout is Perm X. Only the transport varies. -/
structure Family (X : Type u) where
  move : Perm X → Perm X → Perm X → Perm X
  identity : ∀ p d, move p p d = d
  compose : ∀ p q r d, move q r (move p q d) = move p r d

/-- The family (y,p) ↦ Id(a,a). -/
def constant : Family X where
  move _ _ d := d
  identity _ _ := rfl
  compose _ _ _ _ := rfl

/-- The family (y,p) ↦ Id(y,y). -/
def loops : Family X where
  move p q d := act (mul q p.inv) d
  identity p d := by
    have h : mul p p.inv = one := Perm.ext p.restore
    rw [h, act_one]
  compose p q r d := by
    have h : mul (mul r q.inv) (mul q p.inv) = mul r p.inv :=
      Perm.ext fun x => congrArg r.run (q.cancel (p.undo x))
    rw [← act_mul, h]

variable (F : Family X)

def elim (d p : Perm X) := F.move one p d

theorem beta (d : Perm X) : elim F d one = d := F.identity ..

theorem natural (d p q : Perm X) :
    F.move p q (elim F d p) = elim F d q := F.compose ..

theorem unique (d : Perm X) (b : Perm X → Perm X) (h : b one = d)
    (n : ∀ p q, F.move p q (b p) = b q) : b = elim F d := by
  funext p
  exact (n one p).symm.trans (congrArg (F.move one p) h)

inductive Three where | a | b | c

open Three

private def swapAB : Perm Three :=
  let s : Three → Three := fun | a => b | b => a | c => c
  ⟨s, s, fun x => by cases x <;> rfl, fun x => by cases x <;> rfl⟩

private def swapBC : Perm Three :=
  let s : Three → Three := fun | a => a | b => c | c => b
  ⟨s, s, fun x => by cases x <;> rfl, fun x => by cases x <;> rfl⟩

/-- The same loop d and path p, at the same base object, give different
results in the common fiber. -/
theorem disagree : ∃ d p : Perm Three, elim constant d p ≠ elim loops d p := by
  refine ⟨swapAB, swapBC, fun h => ?_⟩
  have e : b = c := congrArg (fun g => Perm.run g a) h
  cases e

/-- No single operation on the erased data can satisfy computation and
naturality for both motives. No nonadmissibility result is implied. -/
theorem no_erased_elim :
    ¬ ∃ J : Perm Three → Perm Three → Perm Three,
      (∀ d, J d one = d) ∧
      (∀ d p q, constant.move p q (J d p) = J d q) ∧
      (∀ d p q, loops.move p q (J d p) = J d q) := by
  rintro ⟨J, h, c, l⟩
  obtain ⟨d, p, ne⟩ := disagree
  exact ne (congrFun ((unique constant d _ (h d) (c d)).symm.trans
    (unique loops d _ (h d) (l d))) p)

end RSTT.Semantics.Motives
