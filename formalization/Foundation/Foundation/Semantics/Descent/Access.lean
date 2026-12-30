import Foundation.Semantics.Descent.Reduction

/-!
# Termination of the comparisons used for descent

The order includes every immediate term argument needed by Heads, and
both branches even without a face proof. The only contextual reduction
is on the subject of an elimination. Variables are closed with a dummy
constant for measuring descent. No typing of that closing map is needed.
-/
namespace RSTT.Descent.Access
open Ordinary
variable {S : Signature}

abbrev Closed (S : Signature) := Tm S 0 0

inductive Simple where
  | base
  | arr (A P : Simple)
  | prod (A P : Simple)
  | shape (P : Simple)

/-- Ignore dependencies, retaining the arities of the eliminations. -/
def erase {n m} : Ty S n m → Simple
  | .unit | .symbol .. | .path .. => .base
  | .pi A P => .arr (erase A) (erase P)
  | .sigma A P => .prod (erase A) (erase P)
  | .ext _ _ P _ => .shape (erase P)

inductive Jump : Closed S → Closed S → Prop where
  | pi : Jump (.app (.lam b) a) (b.sub (TSub.one a))
  | first : Jump (.fst (.pair a b)) a
  | second : Jump (.snd (.pair a b)) b
  | shape : Jump (.eval (.extLam ψ b) s) (b.ps (.single s))
  | left : Jump (.glue p q a b) a
  | right : Jump (.glue p q a b) b
  | app : Jump f g → Jump (.app f a) (.app g a)
  | fst : Jump a b → Jump (.fst a) (.fst b)
  | snd : Jump a b → Jump (.snd a) (.snd b)
  | eval : Jump f g → Jump (.eval f s) (.eval g s)

def center : Ty S 0 0 → Closed S
  | .pi _ (.pi (.path _ a _) _) => a.sub (.one .unit)
  | _ => .unit

@[simp] theorem center_j (A : Ty S 0 0) (a : Closed S) (P : Ty S 0 2) :
    center (Ty.jType A a P) = a := by
  change (a.sub TSub.shift).sub (.one .unit) = _
  rw [Tm.sub_comp]; exact a.sub_id

/-- Terms inspected when reading a type annotation. Close each new
variable by the same dummy used by the ordinary and shape children. -/
inductive Inside : Ty S 0 0 → Closed S → Prop where
  | arg {p q : Nat} {i} {ρ : PSub S p 0} {σ : TSub S 0 q 0} (j : Fin q) :
      Inside (.symbol i ρ σ) (σ j)
  | carrier : Inside A x → Inside (.path A a b) x
  | lhs : Inside (.path A a b) a
  | rhs : Inside (.path A a b) b
  | dom : Inside A x → Inside (.pi A P) x
  | cod : Inside (P.sub (.one .unit)) x → Inside (.pi A P) x
  | fst : Inside A x → Inside (.sigma A P) x
  | snd : Inside (P.sub (.one .unit)) x → Inside (.sigma A P) x
  | ext {I : Cube S} {φ ψ : Shape I} {P : Ty S 1 0} {b : Tm S 1 0} :
      Inside (P.ps (.single .unit)) x → Inside (.ext φ ψ P b) x
  | boundary {I : Cube S} {φ ψ : Shape I} {P : Ty S 1 0} {b : Tm S 1 0} :
      Inside (.ext φ ψ P b) (b.ps (.single .unit))

inductive Child : Closed S → Closed S → Prop where
  | centerJ : Child (.j R d) (center R)
  | annotation : Inside R x → Child (.j R d) x
  | baseJ : Child (.j R d) d
  | refl : Child (.refl a) a
  | lam : Child (.lam b) (b.sub (.one .unit))
  | appL : Child (.app f a) f
  | appR : Child (.app f a) a
  | pairL : Child (.pair a b) a
  | pairR : Child (.pair a b) b
  | fst : Child (.fst a) a
  | snd : Child (.snd a) a
  | ext : Child (.extLam ψ b) (b.ps (.single .unit))
  | eval : Child (.eval f s) f

def Down (b a : Closed S) := Child a b ∨ Jump a b

abbrev Safe (a : Closed S) := Acc Down a

def Red : Simple → Closed S → Prop
  | .base, a => Safe a
  | .arr A P, f => Safe f ∧ ∀ x, Red A x → Red P (.app f x)
  | .prod A P, a => Safe a ∧ Red A (.fst a) ∧ Red P (.snd a)
  | .shape P, f => Safe f ∧ ∀ s, Red P (.eval f s)

variable {a b f : Closed S} {A P : Simple}

theorem safe (r : Red A a) : Safe a := by
  cases A <;> simp only [Red] at r <;> first | exact r | exact r.1

def Neutral : Closed S → Prop
  | .lam .. | .pair .. | .extLam .. => False
  | _ => True

theorem expand (A : Simple) (h : Neutral a)
    (sub : ∀ b, Child a b → Safe b) (step : ∀ b, Jump a b → Red A b) : Red A a := by
  induction A generalizing a <;>
    have s : Safe a := .intro _ fun b d => d.elim (sub b) (fun i => safe (step b i))
  case base => exact s
  case arr U V _ ih =>
    refine ⟨s,fun x t => ih (a := .app a x) trivial ?_ ?_⟩
    · intro _ i; cases i; exact s; exact safe t
    · intro _ i
      cases i with
      | pi => exact False.elim h
      | app k => exact (step _ k).2 x t
  case prod U V ih jh =>
    refine ⟨s,?_,?_⟩
    · apply ih (a := .fst a) trivial
      · intro _ i; cases i; exact s
      · intro _ i; cases i with
        | first => exact False.elim h
        | fst k => exact (step _ k).2.1
    · apply jh (a := .snd a) trivial
      · intro _ i; cases i; exact s
      · intro _ i; cases i with
        | second => exact False.elim h
        | snd k => exact (step _ k).2.2
  case shape U ih =>
    refine ⟨s,fun x => ih (a := .eval a x) trivial ?_ ?_⟩
    · intro _ i; cases i; exact s
    · intro _ i; cases i with
      | shape => exact False.elim h
      | eval k => exact (step _ k).2 x

theorem dummy (A : Simple) : Red A (.unit : Closed S) :=
  expand _ trivial (by intro _ i; cases i) (by intro _ i; cases i)

theorem lambda {b : Tm S 0 1} (h : ∀ a, Red A a → Red P (b.sub (.one a))) :
    Red (.arr A P) (.lam b) := by
  have s : Safe (.lam b) := .intro _ fun _ d => by
    rcases d with i|i
    · cases i; exact safe (h _ (dummy _))
    · cases i
  refine ⟨s, fun a r => expand _ trivial ?_ ?_⟩
  · intro _ i; cases i; exact s; exact safe r
  · intro _ i; cases i with
    | pi => exact h a r
    | app k => cases k

theorem pair (t : Red A a) (u : Red P b) : Red (.prod A P) (.pair a b) := by
  have s : Safe (.pair a b) := .intro _ fun _ d => by
    rcases d with i|i
    · cases i; exact safe t; exact safe u
    · cases i
  refine ⟨s,expand _ trivial ?_ ?_,expand _ trivial ?_ ?_⟩
  · intro _ i; cases i; exact s
  · intro _ i; cases i with
    | first => exact t
    | fst k => cases k
  · intro _ i; cases i; exact s
  · intro _ i; cases i with
    | second => exact u
    | snd k => cases k

theorem extend {I : Cube S} {ψ : Shape I} {b : Tm S 1 0}
    (h : ∀ s, Red P (b.ps (.single s))) : Red (.shape P) (.extLam ψ b) := by
  have s : Safe (.extLam ψ b) := .intro _ fun _ d => by
    rcases d with i|i
    · cases i; exact safe (h .unit)
    · cases i
  refine ⟨s, fun x => expand _ trivial ?_ ?_⟩
  · intro _ i; cases i; exact s
  · intro _ i; cases i with
    | shape => exact h x
    | eval k => cases k

end RSTT.Descent.Access
