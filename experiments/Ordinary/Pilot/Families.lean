import Pilot.Related

/-!
A family respects related assignments at every binder depth. Keeping
the components in this predicate lets application and projection use
the invariant of the function or pair, even after conversion.
-/
open RSTT RSTT.Simplicial
namespace Pilot

variable {n m k l : Nat} {B U : Base n} {Γ : Ctx n m} {Θ : Ctx n l} {Ω : Ctx n k}
  {σ τ : Sub n m l} {μ ν : Sub n l k} {A C : Ty n m} {a b : Tm n m}
  {P Q : Ty n (m+1)}

def Compares (B : Base n) (Γ : Ctx n m) (A : Ty n m) : Type :=
  ∀ {l} {U : Base n} {Θ : Ctx n l} {σ τ : Sub n m l}, Related B Γ U Θ σ τ →
    D U Θ (.te (A.sub σ) (A.sub τ))

inductive Family {n : Nat} (B : Base n) : {m : Nat} → Ctx n m → Ty n m → Type where
  | unit {m : Nat} {Γ : Ctx n m} : D B Γ .ctx → Family B Γ .unit
  | path {m : Nat} {Γ : Ctx n m} {A : Ty n m} {a b : Tm n m} :
      D B Γ (.ty (.path A a b)) → Compares B Γ (.path A a b) → Family B Γ (.path A a b)
  | pi {m : Nat} {Γ : Ctx n m} {A : Ty n m} {P : Ty n (m+1)} :
      Family B Γ A → Family B (Γ.snoc A) P → Family B Γ (.pi A P)
  | sigma {m : Nat} {Γ : Ctx n m} {A : Ty n m} {P : Ty n (m+1)} :
      Family B Γ A → Family B (Γ.snoc A) P → Family B Γ (.sigma A P)

def Family.form {m : Nat} {Γ : Ctx n m} {A : Ty n m} (g : Family B Γ A) : D B Γ (.ty A) :=
  match g with
  | .unit w => .unitF w
  | .path d _ => d
  | .pi a p => .piF a.form p.form
  | .sigma a p => .sigmaF a.form p.form

def Family.compare {m : Nat} {Γ : Ctx n m} {A : Ty n m} (g : Family B Γ A) :
    Compares B Γ A :=
  match g with
  | .unit _ => fun h => .tyRefl (.unitF h.left.target)
  | .path _ r => r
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

def Family.subst {m l : Nat} {Γ : Ctx n m} {A : Ty n m} {Θ : Ctx n l} {σ : Sub n m l}
    (g : Family B Γ A) (f : Stable B Γ Θ σ) : Family B Θ (A.sub σ) :=
  match g with
  | .unit _ => .unit f.fit.target
  | .path d r => by
    refine .path (d.replace f.fit) ?_
    intro k U Ω μ ν h
    have t := r (f.pull h)
    rw [← Ty.sub_comp, ← Ty.sub_comp] at t
    exact t
  | .pi a p => .pi (a.subst f) (p.subst (f.under a.form))
  | .sigma a p => .sigma (a.subst f) (p.subst (f.under a.form))

def Family.change (p : Family B (Γ.snoc A) P) (e : D B Γ (.te A C)) :
    Family B (Γ.snoc C) P := by
  let r := e.regular
  let c := D.snoc r.ctx r.out.2
  let h := (CtxEq.snoc (.refl r.ctx) r.out.2 r.out.1 (.tySym e)).fit
  have t : Stable B (Γ.snoc A) (Γ.snoc C) Tm.var := by
    refine .identity h ?_
    intro i
    cases i using Fin.cases with
    | zero => exact (.tySym e : D B Γ (.te C A)).weaken c
    | succ i => exact .tyRefl (c.lookup i.succ)
  have q := p.subst t
  rw [Ty.sub_id] at q
  exact q

def Compares.convert (r : Compares B Γ A) (e : D B Γ (.te A C)) : Compares B Γ C :=
  fun h => .tyTrans (.tySym (h.lhs e)) (.tyTrans (r h) (h.rhs e))

/-- Transport in both directions. The binder cases transport the
codomain over the original domain before changing its context. -/
def D.familyEquiv {m : Nat} {Γ : Ctx n m} {A C : Ty n m} (d : D B Γ (.te A C)) :
    (Family B Γ A → Family B Γ C) × (Family B Γ C → Family B Γ A) :=
  match d with
  | .tyRefl _ => (id, id)
  | .tySym e => e.familyEquiv.swap
  | .tyTrans e f =>
    let u := e.familyEquiv
    let v := f.familyEquiv
    (v.1 ∘ u.1, u.2 ∘ v.2)
  | .pathEq e x y =>
    let z := D.pathEq e x y
    let r := z.regular.out
    (fun g => .path r.2 (Compares.convert g.compare z),
     fun g => .path r.1 (Compares.convert g.compare (.tySym z)))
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

end Pilot
