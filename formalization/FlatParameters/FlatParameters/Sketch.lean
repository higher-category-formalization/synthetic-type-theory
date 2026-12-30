import FlatParameters.Reduce
import FlatParameters.Uniform

/-! A certificate language for repeated dependent eliminations.
Only ascriptions and the split motive are erased. -/
namespace RSTT.FlatParameters.Derivation
open TT LICS.Mode
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

inductive Code where
| var (i : Nat)
| univ (i : Nat)
| basic (c : Basic)
| bind (o : Binder) (a b : Code)
| one (o : Unary) (x : Code)
| two (o : Binary) (x y : Code)
| pack (a x y : Code)
| casesOnPair (x m f : Code)
| pathMapAt (i : Nat) (a b : Code)
| asType (x a : Code)
deriving Repr

def Code.raw : Code → Expr
| .var i => .var i
| .univ i => .univ i
| .basic c => .basic c
| .bind o a b => .bind o a.raw b.raw
| .one o x => .one o x.raw
| .two o x y => .two o x.raw y.raw
| .pack a x y => .pack a.raw x.raw y.raw
| .casesOnPair x _ f => .two .split x.raw f.raw
| .pathMapAt i a b => idToEquiv i a.raw b.raw
| .asType x _ => x.raw

def embed : Expr → Code
| .var i => .var i
| .univ i => .univ i
| .basic c => .basic c
| .bind o a b => .bind o (embed a) (embed b)
| .one o x => .one o (embed x)
| .two o x y => .two o (embed x) (embed y)
| .pack a x y => .pack (embed a) (embed x) (embed y)

@[simp] theorem raw_embed (x : Expr) : (embed x).raw = x := by
  induction x <;> simp_all [embed,Code.raw]

structure Scope where
  env : Env
  access : ∀ i μ, Decidable (env.use i μ)

namespace Scope
def empty : Scope := ⟨.empty,fun i _ => isFalse fun ⟨h,_⟩ => Nat.not_lt_zero i h⟩
def lock (s : Scope) (μ : Mode) : Scope :=
  ⟨s.env.lock μ,fun i ν => s.access i (μ ⋆ ν)⟩
def snoc (s : Scope) (μ : Mode) (a : Expr) : Scope :=
  ⟨s.env.snoc μ a,fun
    | 0, ν => decidable_of_iff _ (Env.use_zero (Γ := s.env) (μ := μ) (a := a) (ν := ν)).symm
    | i+1, ν => @decidable_of_iff _ _ Env.use_succ.symm (s.access i ν)⟩
def bind (s : Scope) := s.snoc .plain

end Scope
abbrev Answer (s : Scope) (t : Code) := Option { a : Expr // Every s.env t.raw a }
abbrev Engine := (s : Scope) → (t : Code) → Answer s t

def levelOf (f : Engine) (s : Scope) (t : Code) :
    Option { i : Nat // Every s.env t.raw (.univ i) } := do
  let some ⟨.univ i,h⟩ := f s t | none
  return ⟨i,h⟩

def sortOf (f : Engine) (s : Scope) (t : Expr) :
    Option { i : Nat // Every s.env t (.univ i) } := do
  let some ⟨i,h⟩ := levelOf f s (embed t) | none
  return ⟨i,by rw [raw_embed] at h; exact h⟩

def check (f : Engine) (s : Scope) (t : Code) (a : Expr) :
    Option (PLift (Every s.env t.raw a)) := do
  let some ⟨b,h⟩ := f s t | none
  if e : b = a then return ⟨e ▸ h⟩
  let some ⟨p⟩ := conversion b a | none
  let some ⟨_,k⟩ := sortOf f s a | none
  return ⟨h.conv k p⟩

end RSTT.FlatParameters.Derivation
