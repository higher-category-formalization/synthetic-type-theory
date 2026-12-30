import Foundation.RSTT.Ordinary.Related

/-!
A family respects related assignments at every binder depth. Keeping
the components in this predicate lets application and projection use
the invariant of the function or pair, even after conversion.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S}

variable {n m k l : Nat} {B U : Base T n} {Γ : Ctx S n m} {Θ : Ctx S n l} {Ω : Ctx S n k}
  {σ τ : TSub S n m l} {μ ν : TSub S n l k} {A C : Ty S n m} {a b : Tm S n m}
  {P Q : Ty S n (m+1)}

def Compares (B : Base T n) (Γ : Ctx S n m) (A : Ty S n m) : Type :=
  ∀ {l} {U : Base T n} {Θ : Ctx S n l} {σ τ : TSub S n m l}, Related B Γ U Θ σ τ →
    Derivation U Θ (.te (A.sub σ) (A.sub τ))

inductive Family {n : Nat} (B : Base T n) : {m : Nat} → Ctx S n m → Ty S n m → Type where
  | unit {m : Nat} {Γ : Ctx S n m} : Derivation B Γ .ctx → Family B Γ .unit
  | symbol {m k l : Nat} {Γ : Ctx S n m} {i : Nat} {ρ : PSub S k n} {σ : TSub S n l m} :
      IsType B Γ (.symbol i ρ σ) → Compares B Γ (.symbol i ρ σ) → Family B Γ (.symbol i ρ σ)
  | path {m : Nat} {Γ : Ctx S n m} {A : Ty S n m} {a b : Tm S n m} :
      Derivation B Γ (.ty (.path A a b)) → Compares B Γ (.path A a b) → Family B Γ (.path A a b)
  | ext {m : Nat} {Γ : Ctx S n m} {I : Cube S} {φ ψ : Shape I}
      {F : Ty S (n+1) m} {a : Tm S (n+1) m} :
      IsType B Γ (.ext φ ψ F a) → Compares B Γ (.ext φ ψ F a) → Family B Γ (.ext φ ψ F a)
  | pi {m : Nat} {Γ : Ctx S n m} {A : Ty S n m} {P : Ty S n (m+1)} :
      Family B Γ A → Family B (Γ.snoc A) P → Family B Γ (.pi A P)
  | sigma {m : Nat} {Γ : Ctx S n m} {A : Ty S n m} {P : Ty S n (m+1)} :
      Family B Γ A → Family B (Γ.snoc A) P → Family B Γ (.sigma A P)

def Family.form {m : Nat} {Γ : Ctx S n m} {A : Ty S n m} (g : Family B Γ A) : Derivation B Γ (.ty A) :=
  match g with
  | .unit w => .unitF w
  | .symbol d _ | .path d _ => d
  | .ext d _ => d
  | .pi a p => .piF a.form p.form
  | .sigma a p => .sigmaF a.form p.form

def Family.compare {m : Nat} {Γ : Ctx S n m} {A : Ty S n m} (g : Family B Γ A) :
    Compares B Γ A :=
  match g with
  | .unit _ => fun h => .tyRefl (.unitF h.left.target)
  | .symbol _ r | .path _ r => r
  | .ext _ r => r
  | .pi a p => fun h =>
    let e := a.compare h
    .piEq (h.lhs a.form) e (p.compare (h.lift e))
  | .sigma a p => fun h =>
    let e := a.compare h
    .sigmaEq (h.lhs a.form) e (p.compare (h.lift e))

def Family.piParts (g : Family B Γ (.pi A P)) : Family B Γ A × Family B (Γ.snoc A) P :=
  match g with
  | .pi a p => (a, p)

def Family.sigmaParts (g : Family B Γ (.sigma A P)) : Family B Γ A × Family B (Γ.snoc A) P :=
  match g with
  | .sigma a p => (a, p)

def Family.subst {m l : Nat} {Γ : Ctx S n m} {A : Ty S n m} {Θ : Ctx S n l} {σ : TSub S n m l}
    (g : Family B Γ A) (f : Stable B Γ Θ σ) : Family B Θ (A.sub σ) :=
  match g with
  | .unit _ => .unit f.fit.target
  | .symbol d r => by
    refine .symbol (d.replace f.fit) ?_
    intro k U Ω μ ν h
    have t := r (f.pull h)
    rw [← Ty.sub_comp, ← Ty.sub_comp] at t
    exact t
  | .path d r => by
    refine .path (d.replace f.fit) ?_
    intro k U Ω μ ν h
    have t := r (f.pull h)
    rw [← Ty.sub_comp, ← Ty.sub_comp] at t
    exact t
  | .ext d r => by
    refine .ext (d.replace f.fit) ?_
    intro k U Ω μ ν h
    have t := r (f.pull h)
    rw [← Ty.sub_comp, ← Ty.sub_comp] at t
    exact t
  | .pi a p => .pi (a.subst f) (p.subst (f.under a.form))
  | .sigma a p => .sigma (a.subst f) (p.subst (f.under a.form))

def Family.change (p : Family B (Γ.snoc A) P) (e : Derivation B Γ (.te A C)) :
    Family B (Γ.snoc C) P := by
  let r := e.regular
  let c := Derivation.snoc r.ctx r.out.2
  let h := (CtxEq.snoc (.refl r.ctx) r.out.2 r.out.1 (.tySym e)).fit
  have t : Stable B (Γ.snoc A) (Γ.snoc C) Tm.var := by
    refine .identity h ?_
    intro i
    cases i using Fin.cases with
    | zero => exact (.tySym e : Derivation B Γ (.te C A)).weaken c
    | succ i => exact .tyRefl (c.lookup i.succ)
  have q := p.subst t
  rw [Ty.sub_id] at q
  exact q

def Compares.convert (r : Compares B Γ A) (e : Derivation B Γ (.te A C)) : Compares B Γ C :=
  fun h => .tyTrans (.tySym (h.lhs e)) (.tyTrans (r h) (h.rhs e))

/-- Transport in both directions. The binder cases transport the
codomain over the original domain before changing its context. -/
def Derivation.familyEquiv {m : Nat} {Γ : Ctx S n m} {A C : Ty S n m} (d : Derivation B Γ (.te A C)) :
    (Family B Γ A → Family B Γ C) × (Family B Γ C → Family B Γ A) :=
  match d with
  | .tyRefl _ => (id, id)
  | .tySym e => e.familyEquiv.swap
  | .tyTrans e f =>
    let u := e.familyEquiv
    let v := f.familyEquiv
    (v.1 ∘ u.1, u.2 ∘ v.2)
  | .symbolEq a x y e f =>
    let z := Derivation.symbolEq a x y e f
    (fun g => .symbol y (Compares.convert g.compare z),
     fun g => .symbol x (Compares.convert g.compare (.tySym z)))
  | .pathEq e x y =>
    let z := Derivation.pathEq e x y
    let r := z.regular.out
    (fun g => .path r.2 (Compares.convert g.compare z),
     fun g => .path r.1 (Compares.convert g.compare (.tySym z)))
  | .extEq j w c a =>
    let z := Derivation.extEq j w c a
    let r := z.regular.out
    (fun g => .ext r.2 (Compares.convert g.compare z),
     fun g => .ext r.1 (Compares.convert g.compare (.tySym z)))
  | .piEq _ e f =>
    let u := e.familyEquiv
    let v := f.familyEquiv
    (fun g => .pi (u.1 g.piParts.1) ((v.1 g.piParts.2).change e),
     fun g => .pi (u.2 g.piParts.1) (v.2 (g.piParts.2.change (.tySym e))))
  | .sigmaEq _ e f =>
    let u := e.familyEquiv
    let v := f.familyEquiv
    (fun g => .sigma (u.1 g.sigmaParts.1) ((v.1 g.sigmaParts.2).change e),
     fun g => .sigma (u.2 g.sigmaParts.1) (v.2 (g.sigmaParts.2.change (.tySym e))))

end RSTT.Ordinary
