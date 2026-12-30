import Std

/-!
Two disjoint de Bruijn scopes. The first counts points, the second terms.
This is a binding fragment only: annotations, tope assumptions, and typing
are omitted. The equations below are equalities of syntax in Lean.
-/

namespace Proto.Binder

inductive Pt (n : Nat) where
  | var : Fin n → Pt n
  | zero : Pt n
  | pair : Pt n → Pt n → Pt n

abbrev PS (n k : Nat) := Fin n → Pt k

def Pt.sub (ρ : PS n k) : Pt n → Pt k
  | .var i => ρ i
  | .zero => .zero
  | .pair x y => .pair (x.sub ρ) (y.sub ρ)

def shiftP : PS n (n+1) := fun i => .var i.succ

def upP (ρ : PS n k) : PS (n+1) (k+1) :=
  Fin.cases (.var 0) (fun i => (ρ i).sub shiftP)

theorem Pt.comp (p : Pt n) (ρ : PS n k) (τ : PS k l) :
    (p.sub ρ).sub τ = p.sub (fun i => (ρ i).sub τ) := by
  induction p <;> simp [sub, *]

theorem upP_comp (ρ : PS n k) (τ : PS k l) :
    (fun i => (upP ρ i).sub (upP τ)) = upP (fun i => (ρ i).sub τ) := by
  funext i
  cases i using Fin.cases <;> simp [upP, Pt.comp, shiftP, Pt.sub]

inductive Tm : Nat → Nat → Type where
  | var : Fin m → Tm n m
  | lam : Tm n (m+1) → Tm n m
  | app : Tm n m → Tm n m → Tm n m
  | extLam : Tm (n+1) m → Tm n m
  | extApp : Tm n m → Pt n → Tm n m

abbrev TS (n m k : Nat) := Fin m → Tm n k
abbrev Ren (m k : Nat) := Fin m → Fin k

def upR (r : Ren m k) : Ren (m+1) (k+1) :=
  Fin.cases 0 (fun i => (r i).succ)

namespace Tm

def trename (r : Ren m k) : Tm n m → Tm n k
  | .var i => .var (r i)
  | .lam t => .lam (t.trename (upR r))
  | .app f x => .app (f.trename r) (x.trename r)
  | .extLam t => .extLam (t.trename r)
  | .extApp f p => .extApp (f.trename r) p

def psub (ρ : PS n k) : Tm n m → Tm k m
  | .var i => .var i
  | .lam t => .lam (t.psub ρ)
  | .app f x => .app (f.psub ρ) (x.psub ρ)
  | .extLam t => .extLam (t.psub (upP ρ))
  | .extApp f p => .extApp (f.psub ρ) (p.sub ρ)

def upT (σ : TS n m k) : TS n (m+1) (k+1) :=
  Fin.cases (.var 0) (fun i => (σ i).trename Fin.succ)

def underPoint (σ : TS n m k) : TS (n+1) m k :=
  fun i => (σ i).psub shiftP

def tsub (σ : TS n m k) : Tm n m → Tm n k
  | .var i => σ i
  | .lam t => .lam (t.tsub (upT σ))
  | .app f x => .app (f.tsub σ) (x.tsub σ)
  | .extLam t => .extLam (t.tsub (underPoint σ))
  | .extApp f p => .extApp (f.tsub σ) p

theorem psub_comp (t : Tm n m) (ρ : PS n k) (τ : PS k l) :
    (t.psub ρ).psub τ = t.psub (fun i => (ρ i).sub τ) := by
  induction t generalizing k l <;> simp [psub, Pt.comp, upP_comp, *]

theorem psub_trename (t : Tm n m) (ρ : PS n k) (r : Ren m l) :
    (t.trename r).psub ρ = (t.psub ρ).trename r := by
  induction t generalizing k l <;> simp [trename, psub, *]

theorem psub_upT (σ : TS n m l) (ρ : PS n k) :
    (fun i => (upT σ i).psub ρ) = upT (fun i => (σ i).psub ρ) := by
  funext i
  cases i using Fin.cases <;> simp [upT, psub, psub_trename]

theorem psub_underPoint (σ : TS n m l) (ρ : PS n k) :
    (fun i => (underPoint σ i).psub (upP ρ)) =
      underPoint (fun i => (σ i).psub ρ) := by
  funext i
  simp [underPoint, psub_comp, shiftP, Pt.sub, upP]

/-- The ordinary substitution must itself be reindexed by the point substitution. -/
theorem psub_tsub (t : Tm n m) (ρ : PS n k) (σ : TS n m l) :
    (t.tsub σ).psub ρ = (t.psub ρ).tsub (fun i => (σ i).psub ρ) := by
  induction t generalizing k l <;> simp [tsub, psub, psub_upT, psub_underPoint, *]

theorem trename_comp (t : Tm n m) (r : Ren m k) (s : Ren k l) :
    (t.trename r).trename s = t.trename (fun i => s (r i)) := by
  induction t generalizing k l <;> simp [trename, *]
  congr 2
  funext i
  cases i using Fin.cases <;> simp [upR]

theorem trename_tsub (t : Tm n m) (σ : TS n m k) (r : Ren k l) :
    (t.tsub σ).trename r = t.tsub (fun i => (σ i).trename r) := by
  induction t generalizing k l <;> simp [trename, tsub, *]
  · congr 2
    funext i
    cases i using Fin.cases <;> simp [upT, upR, trename, trename_comp]
  · congr 2
    funext i
    simp [underPoint, psub_trename]

theorem tsub_trename (t : Tm n m) (r : Ren m k) (σ : TS n k l) :
    (t.trename r).tsub σ = t.tsub (fun i => σ (r i)) := by
  induction t generalizing k l <;> simp [trename, tsub, *]
  · congr 2
    funext i
    cases i using Fin.cases <;> simp [upR, upT]
  · rfl

theorem tsub_comp (t : Tm n m) (σ : TS n m k) (τ : TS n k l) :
    (t.tsub σ).tsub τ = t.tsub (fun i => (σ i).tsub τ) := by
  induction t generalizing k l <;> simp [tsub, *]
  · congr 2
    funext i
    cases i using Fin.cases <;> simp [upT, tsub, tsub_trename, trename_tsub]
  · congr 2
    funext i
    exact (psub_tsub (σ i) shiftP τ).symm

-- The two free variables of the substitution image stay free under both binders.
example :
    let σ : TS 1 1 1 := fun _ => .extApp (.var 0) (.var 0)
    tsub σ (.lam (.extLam (.var 1))) =
      .lam (.extLam (.extApp (.var 1) (.var 1))) := by
  rfl

end Tm
end Proto.Binder
