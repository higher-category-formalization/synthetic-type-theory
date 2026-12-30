import Std

/-!
Why a last-rule proof for (2.2) can get stuck (RS v5, pp. 9–10).

Keep the ambient points s,t and the assumption s ≡ t fixed. There is a free
family F, a fixed parameter c : F(s), and h(p,–) : F(p) → F(p). Type indices
below are points: typing at p means typing at F(p). The extra n points are
fresh. The only conversions identify s and t, leaving fresh points distinct.

This is a test of lifting a substitution through one specific premise. It
does not rule out a different derivation, admissibility of (*), or a lift
in a theory with more operations. Only typing is needed for this test.
-/
namespace Proto.Obstruction

inductive Pt (n : Nat) where
  | s | t
  | fresh (i : Fin n)

-- Normal forms for point equality in the fixed tope context.
def Pt.key : Pt n → Option (Fin n)
  | .s | .t => none
  | .fresh i => some i

inductive Tm (n m : Nat) where
  | var (i : Fin m)
  | c
  | h (p : Pt n) (a : Tm n m)

abbrev Ctx (n m : Nat) := Fin m → Pt n
def emptyCtx : Ctx n 0 := Fin.elim0

inductive Typed (Γ : Ctx n m) : Tm n m → Pt n → Prop where
  | var (i) : Typed Γ (.var i) (Γ i)
  | c : Typed Γ .c .s
  | h : Typed Γ a p → Typed Γ (.h p a) p
  | conv : Typed Γ a p → p.key = q.key → Typed Γ a q

-- Generic premise for (2.2), with u fresh and x : F(u).
def u : Pt 1 := .fresh 0
def generic : Tm 1 1 := .h u (.var 0)
theorem premise : Typed (fun _ => u) generic u :=
  .h (.var 0)

def Pt.atPoint (r : Pt 0) : Pt 1 → Pt 0
  | .s => .s
  | .t => .t
  | .fresh _ => r

def Tm.atPoint (r : Pt 0) : Tm 1 m → Tm 0 m
  | .var i => .var i
  | .c => .c
  | .h p a => .h (Pt.atPoint r p) (a.atPoint r)

def Tm.replace (b : Tm n 0) : Tm n 1 → Tm n 0
  | .var _ => b
  | .c => .c
  | .h p a => .h p (Tm.replace b a)

-- The two specializations agree in type even in the left context x : F(s).
theorem specialized :
    Typed (fun _ => .s) (generic.atPoint .s) .s ∧
    Typed (fun _ => .s) (generic.atPoint .t) .s := by
  change Typed (fun _ => .s) (.h .s (.var 0) : Tm 0 1) .s ∧
         Typed (fun _ => .s) (.h .t (.var 0) : Tm 0 1) .s
  exact ⟨.h (.var 0), .conv (.h (.conv (.var 0) rfl)) rfl⟩

-- The later substitution x := c and both resulting typings.
theorem after :
    Typed emptyCtx (.c : Tm 0 0) .s ∧
    Typed emptyCtx (Tm.replace .c (generic.atPoint .s)) .s ∧
    Typed emptyCtx (Tm.replace .c (generic.atPoint .t)) .s := by
  change Typed emptyCtx (.c : Tm 0 0) .s ∧
         Typed emptyCtx (.h .s .c : Tm 0 0) .s ∧
         Typed emptyCtx (.h .t .c : Tm 0 0) .s
  exact ⟨.c, .h .c, .conv (.h (.conv .c rfl)) rfl⟩

-- Inverting the typing rules excludes *every* candidate for the image of x
-- before specialization. The target contains no ordinary variables.
theorem closed_index {a : Tm n 0} {p : Pt n}
    (d : Typed emptyCtx a p) : p.key = none := by
  induction d with
  | var i => exact Fin.elim0 i
  | c => rfl
  | h _ ih => exact ih
  | conv _ e ih => exact e.symm.trans ih

theorem no_uniform_substitution : ¬ ∃ a : Tm 1 0, Typed emptyCtx a u := by
  rintro ⟨a, d⟩
  have e := closed_index d
  cases e

end Proto.Obstruction
