import Std

/-!
Test of ordinary substitution into equality (Riehl–Shulman v5, p. 10).
Point and tope contexts are held fixed. This toy calculus checks scope and
variable types, omitting context formation and the other RSTT judgments.
-/

namespace Proto.Telescope

inductive Tm (m : Nat) where
  | var (i : Fin m)
  | pair (s t : Tm m)
  | fst (s : Tm m)

inductive Ty (m : Nat) where
  | base
  | fiber (x : Tm m)
  | family (x y : Tm m)
  | prod (A B : Ty m)

abbrev Sub (m n : Nat) := Fin m → Tm n

def Tm.sub (σ : Sub m n) : Tm m → Tm n
  | .var i => σ i
  | .pair s t => .pair (s.sub σ) (t.sub σ)
  | .fst s => .fst (s.sub σ)

def Ty.sub (σ : Sub m n) : Ty m → Ty n
  | .base => .base
  | .fiber x => .fiber (x.sub σ)
  | .family x y => .family (x.sub σ) (y.sub σ)
  | .prod A B => .prod (A.sub σ) (B.sub σ)

def shift : Sub n (n + 1) := fun i => .var i.succ
def single (a : Tm m) : Sub (m + 1) m := Fin.cases a Tm.var

def lift (σ : Sub m n) : Sub (m + 1) (n + 1) :=
  Fin.cases (.var 0) (fun i => (σ i).sub shift)

def under (σ : Sub m n) : (k : Nat) → Sub (m + k) (n + k)
  | 0 => σ
  | k + 1 => lift (under σ k)

-- A prefix stores full scopes. A suffix stores its starting scope and length.
inductive Ctx : Nat → Type where
  | nil : Ctx 0
  | snoc : Ctx m → Ty m → Ctx (m + 1)

inductive Suffix (m : Nat) : Nat → Type where
  | nil : Suffix m 0
  | snoc : Suffix m k → Ty (m + k) → Suffix m (k + 1)

def Ctx.lookup : Ctx m → Fin m → Ty m
  | .nil => Fin.elim0
  | .snoc Γ A => Fin.cases (A.sub shift) (fun i => (Γ.lookup i).sub shift)

def Suffix.append (Γ : Ctx m) : Suffix m k → Ctx (m + k)
  | .nil => Γ
  | .snoc Δ A => .snoc (Δ.append Γ) A

def Suffix.sub (σ : Sub m n) : Suffix m k → Suffix n k
  | .nil => .nil
  | .snoc (k := j) Δ A => .snoc (Δ.sub σ) (A.sub (under σ j))

-- The inserted term is weakened once per declaration in the suffix.
def slot (m : Nat) : (k : Nat) → Fin (m + 1 + k)
  | 0 => 0
  | k + 1 => (slot m k).succ

def weaken (a : Tm m) : (k : Nat) → Tm (m + k)
  | 0 => a
  | k + 1 => (weaken a k).sub shift

theorem under_slot (a : Tm m) (k : Nat) :
    under (single a) k (slot m k) = weaken a k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [under, lift, slot, weaken, ih]

inductive Typing (Γ : Ctx m) : Tm m → Ty m → Type where
  | var (i : Fin m) : Typing Γ (.var i) (Γ.lookup i)
  | pair : Typing Γ a A → Typing Γ b B → Typing Γ (.pair a b) (.prod A B)
  | fst : Typing Γ t (.prod A B) → Typing Γ (.fst t) A

inductive TmEq : {m : Nat} → Ctx m → Tm m → Tm m → Ty m → Type where
  | beta : Typing Γ a A → Typing Γ b B → TmEq Γ (.fst (.pair a b)) a A
  /-- Primitive (*), reading the RHS as b'[a/x]. This does not prove admissibility. -/
  | star {Γ : Ctx m} {A : Ty m} {a : Tm m} (Δ : Suffix (m + 1) k)
      {b b' : Tm (m + 1 + k)} {B : Ty (m + 1 + k)}
      (ha : Typing Γ a A) (e : TmEq (Δ.append (.snoc Γ A)) b b' B) :
      TmEq ((Δ.sub (single a)).append Γ)
        (b.sub (under (single a) k)) (b'.sub (under (single a) k))
        (B.sub (under (single a) k))

-- Γ = (u : A, v : A). Replace x by u under y : F(x), z : G(x,y).
def baseCtx : Ctx 2 := .snoc (.snoc .nil .base) .base
def tail : Suffix 3 2 :=
  .snoc (.snoc .nil (.fiber (.var 0))) (.family (.var 1) (.var 0))

def before : TmEq (tail.append (baseCtx.snoc .base))
    (.fst (.pair (.pair (.var 2) (.var 0)) (.var 1)))
    (.pair (.var 2) (.var 0)) (.prod .base (.family (.var 2) (.var 1))) :=
  .beta (.pair (.var 2) (.var 0)) (.var 1)

-- The index of u is 1 in Γ, 2 after y and 3 after z. The entire result reduces.
example : TmEq ((baseCtx.snoc (.fiber (.var 1))).snoc (.family (.var 2) (.var 0)))
    (.fst (.pair (.pair (.var 3) (.var 0)) (.var 1)))
    (.pair (.var 3) (.var 0)) (.prod .base (.family (.var 3) (.var 1))) :=
  .star tail (.var 1) before

end Proto.Telescope
