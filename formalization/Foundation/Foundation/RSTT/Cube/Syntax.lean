import Std

/-!
# Cubes and points

RS v5, §2.1, Figure 1. Cubes carry no free variables. A point has a scope
but no intrinsic sort. Index zero always denotes the newest variable.
-/
namespace RSTT

/-- The extra symbols needed for §3.1. Constants have atomic sorts and
each relation is binary on a single atomic sort. Laws live in `Theory`. -/
structure Signature where
  Atom : Type
  Const : Type
  Rel : Type
  sort : Const → Atom
  domain : Rel → Atom

/-- The bare theory of finite products has no extra generators. -/
def Signature.empty : Signature :=
  ⟨Empty, Empty, Empty, Empty.elim, Empty.elim⟩

/-- Cube formation is intrinsic. Products remember their bracketing. -/
inductive Cube (S : Signature) where
  | unit
  | prod (I J : Cube S)
  | atom (a : S.Atom)

abbrev CubeCtx (S : Signature) (n : Nat) := Fin n → Cube S

variable {S : Signature} {n : Nat}

namespace CubeCtx
def empty : CubeCtx S 0 := Fin.elim0
def push (Ξ : CubeCtx S n) (I : Cube S) : CubeCtx S (n+1) := Fin.cases I Ξ
def single (I : Cube S) : CubeCtx S 1 := fun _ => I

@[simp] theorem push_zero (Ξ : CubeCtx S n) (I : Cube S) : push Ξ I 0 = I := rfl
@[simp] theorem push_succ (Ξ : CubeCtx S n) (I : Cube S) (i : Fin n) :
    push Ξ I i.succ = Ξ i := rfl
end CubeCtx

inductive Point (S : Signature) (n : Nat) where
  | var (i : Fin n)
  | unit
  | pair (s t : Point S n)
  | fst (t : Point S n)
  | snd (t : Point S n)
  | const (c : S.Const)

/-- The point typing judgment of Figure 1, extended by the declared constants. -/
inductive Typed (Ξ : CubeCtx S n) : Point S n → Cube S → Prop where
  | var (i) : Typed Ξ (.var i) (Ξ i)
  | unit : Typed Ξ .unit .unit
  | pair : Typed Ξ s I → Typed Ξ t J → Typed Ξ (.pair s t) (.prod I J)
  | fst : Typed Ξ t (.prod I J) → Typed Ξ (.fst t) I
  | snd : Typed Ξ t (.prod I J) → Typed Ξ (.snd t) J
  | const (c) : Typed Ξ (.const c) (.atom (S.sort c))

theorem Typed.unique {Ξ : CubeCtx S n} {t : Point S n} {I J : Cube S}
    (d : Typed Ξ t I) (e : Typed Ξ t J) : I = J := by
  induction d generalizing J with
  | var | unit | const => cases e; rfl
  | pair _ _ ih jh =>
    cases e with
    | pair s t => rw [ih s, jh t]
  | fst _ ih =>
    cases e with
    | fst t => exact (Cube.prod.inj (ih t)).1
  | snd _ ih =>
    cases e with
    | snd t => exact (Cube.prod.inj (ih t)).2

end RSTT
