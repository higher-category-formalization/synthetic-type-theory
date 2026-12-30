import Foundation.RSTT.Simplicial.Covariant.Lifting
import Foundation.RSTT.Ordinary.Derived.Identity.BasedCriterion

/-!
# Discrete types (RS 7.1)

Identify discreteness with contractibility of the open-ended arrow
object. No function extensionality occurs in either direction.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A D E : Ty sig n m} {x y z f g h a b c d u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {p : Point sig (n+1)}
  {l : Nat} {Δ : Ctx sig n l} {σ : TSub sig n m l}
  {Y : Ty sig (n+1) m} {P : Ty sig n (m+1)} {s : Point sig n}

def outgoing (A : Ty sig n m) (x : Tm sig n m) : Ty sig n (m+1) :=
  hom (A.sub TSub.shift) (x.sub TSub.shift) (.var 0)

theorem outgoing_sub (A : Ty sig n m) (x : Tm sig n m) (σ : TSub sig n m l) :
    (outgoing A x).sub (TSub.lift σ) = outgoing (A.sub σ) (x.sub σ) := by
  rw [outgoing, hom_sub, Ty.shift_sub, Tm.shift_sub]
  rfl

theorem outgoing_inst (A : Ty sig n m) (x y : Tm sig n m) :
    (outgoing A x).sub (TSub.one y) = hom A x y := by
  rw [outgoing, hom_sub, Ty.drop_inst, Tm.drop_inst]
  rfl

def outForm (a : HasType B Γ x A) : IsType B (Γ.snoc A) (outgoing A x) :=
  homForm (a.wk a.regular.out) a.regular.out.newest

def idtoarr (A : Ty sig n m) (x y : Tm sig n m) : Tm sig n m :=
  .pathMap A x (outgoing A x) (identity x) y

theorem identity_sub (x : Tm sig n m) (σ : TSub sig n m l) :
    (identity x).sub σ = identity (x.sub σ) := by rw [identity, Tm.sub, ← Tm.mixed]; rfl

theorem idtoarr_sub (A : Ty sig n m) (x y : Tm sig n m) (σ : TSub sig n m l) :
    (idtoarr A x y).sub σ = idtoarr (A.sub σ) (x.sub σ) (y.sub σ) := by
  rw [idtoarr, Tm.pathMap_sub, identity_sub, outgoing_sub]
  rfl

def idtoarrTyped (a : HasType B Γ x A) (b : HasType B Γ y A) :
    HasType B Γ (idtoarr A x y) ((Ty.path A x y).arrow (hom A x y)) := by
  rw [← outgoing_inst]
  exact (outForm a).pathMap a (by rw [outgoing_inst]; exact (idEdge a).arrow) b

def idtoarrBeta (a : HasType B Γ x A) :
    TmEq B Γ (.app (idtoarr A x x) (.refl x)) (identity x) (hom A x x) := by
  rw [← outgoing_inst]
  exact (outForm a).transportBeta a (by rw [outgoing_inst]; exact (idEdge a).arrow)

def discreteAt (A : Ty sig n m) (x : Tm sig n m) : Ty sig n m :=
  .pi A ((A.fromPoint x).isEquiv (outgoing A x)
    (idtoarr (A.sub TSub.shift) (x.sub TSub.shift) (.var 0)))

def isDiscrete (A : Ty sig n m) : Ty sig n m :=
  .pi A (discreteAt (A.sub TSub.shift) (.var 0))

theorem discreteAt_sub (A : Ty sig n m) (x : Tm sig n m) (σ : TSub sig n m l) :
    (discreteAt A x).sub σ = discreteAt (A.sub σ) (x.sub σ) := by
  rw [discreteAt, Ty.sub, Ty.isEquiv_sub, Ty.fromPoint_sub, outgoing_sub,
    idtoarr_sub, Ty.shift_sub, Tm.shift_sub]
  rfl

theorem isDiscrete_sub (A : Ty sig n m) (σ : TSub sig n m l) :
    (isDiscrete A).sub σ = isDiscrete (A.sub σ) := by
  rw [isDiscrete, Ty.sub, discreteAt_sub, Ty.shift_sub]
  rfl

def discreteForm (t : IsType B Γ A) : IsType B Γ (isDiscrete A) :=
  let a := t.wk t
  .piF t (.piF a ((idtoarrTyped (t.newest.wk a) a.newest).isEquiv (outForm t.newest)))

def discreteApply (d : Witness B Γ (isDiscrete A)) (a : HasType B Γ x A) (b : HasType B Γ y A) :
    Witness B Γ ((Ty.path A x y).isEquiv (hom A x y) (idtoarr A x y)) := by
  have k := Derivation.app d.typed a
  rw [discreteAt_sub, Ty.drop_inst] at k
  have r := Derivation.app k b
  rw [Ty.isEquiv_sub, outgoing_inst, Ty.fromPoint_inst, idtoarr_sub, Ty.drop_inst, Tm.drop_inst] at r
  exact r.witness

def discreteIntro (t : IsType B Γ A)
    (make : ∀ {l} {Δ : Ctx sig n l} {σ : TSub sig n m l} {x y},
      TypedSubst B Γ Δ σ → HasType B Δ x (A.sub σ) → HasType B Δ y (A.sub σ) →
      Witness B Δ ((Ty.path (A.sub σ) x y).isEquiv (hom (A.sub σ) x y) (idtoarr (A.sub σ) x y))) :
    Witness B Γ (isDiscrete A) := by
  let a := t.wk t
  have h := make (.comp (.shift t.extend) (.shift a.extend)) (x := .var 1) (y := .var 0)
    (by rw [← Ty.sub_comp]; exact t.newest.wk a) (by rw [← Ty.sub_comp]; exact a.newest)
  rw [← Ty.sub_comp] at h
  exact h.lam.lam

def outContr (d : Witness B Γ (isDiscrete A)) (a : HasType B Γ x A) :
    Contr B Γ (.sigma A (outgoing A x)) := by
  refine Total.basedContr (outForm a) a (u := identity x)
    (by rw [outgoing_inst]; exact (idEdge a).arrow) ?_
  intro l Δ σ b r s
  have k := d.subst r
  rw [isDiscrete_sub] at k
  rw [outgoing_sub, outgoing_inst, identity_sub]
  exact discreteApply k (a.replace r) s

def rays (A : Ty sig n m) (x : Tm sig n m) : Ty sig n m := liftAt (A.ps .weaken) x

theorem rays_sub (A : Ty sig n m) (x : Tm sig n m) (σ : TSub sig n m l) :
    (rays A x).sub σ = rays (A.sub σ) (x.sub σ) := by
  rw [rays, liftAt_sub, ← Ty.mixed]
  rfl

theorem rays_ps {j : Nat} (A : Ty sig n m) (x : Tm sig n m) (ρ : PSub sig n j) :
    (rays A x).ps ρ = rays (A.ps ρ) (x.ps ρ) := by
  simp only [rays, liftAt, Ty.ps, Ty.ps_comp, Tm.ps_comp, PSub.weaken_lift]

def constantLine (a : HasType B Γ x A) : Along B Γ (A.ps .weaken) x A :=
  let w := a.regular.ctx
  ⟨⟨⟨.truth⟩, w, a.regular.out.rebase (.enter w.wf line), a.rebase (.enter w.wf lo)⟩,
    a.regular.out, .tyRefl (a.regular.out.rebase (.enter w.wf hi))⟩

theorem constantTotal (A : Ty sig n m) (x : Tm sig n m) :
    lifts (A.ps .weaken) x A = .sigma A (outgoing A x) := by
  rw [lifts, toTarget, outgoing, hom, Ty.mixed]
  rfl

def rayContr (d : Witness B Γ (isDiscrete A)) (a : HasType B Γ x A) :
    Contr B Γ (rays A x) :=
  (constantLine a).contractStart (by rw [constantTotal]; exact outContr d a)

def discreteFromRays (t : IsType B Γ A)
    (make : ∀ {l} {Δ : Ctx sig n l} {σ : TSub sig n m l} {x},
      TypedSubst B Γ Δ σ → HasType B Δ x (A.sub σ) → Contr B Δ (rays (A.sub σ) x)) :
    Witness B Γ (isDiscrete A) := by
  apply discreteIntro t
  intro l Δ σ x y r a b
  have c := (constantLine a).contract (make r a)
  rw [constantTotal] at c
  rw [← outgoing_inst]
  exact Total.pathMapEquiv c a (by rw [outgoing_inst]; exact (idEdge a).arrow) b

/-- A smaller test that reindexes without mentioning path induction. -/
def isLocal (A : Ty sig n m) : Ty sig n m :=
  .pi A (rays (A.sub TSub.shift) (.var 0)).isContr

theorem isLocal_sub (A : Ty sig n m) (σ : TSub sig n m l) :
    (isLocal A).sub σ = isLocal (A.sub σ) := by
  rw [isLocal, Ty.sub, Ty.isContr_sub, rays_sub, Ty.shift_sub]
  rfl

theorem isLocal_ps {j : Nat} (A : Ty sig n m) (ρ : PSub sig n j) :
    (isLocal A).ps ρ = isLocal (A.ps ρ) := by
  unfold isLocal
  rw [Ty.ps]
  have law (C : Ty sig n (m+1)) : C.isContr.ps ρ = (C.ps ρ).isContr := by
    simp only [Ty.isContr, Ty.cone, Ty.fromPoint, Ty.ps, Ty.mixed, Tm.ps]
    rfl
  rw [law, rays_ps, Ty.mixed]
  rfl

def localOfDiscrete (d : Witness B Γ (isDiscrete A)) : Witness B Γ (isLocal A) := by
  let t := d.typed.regular.out.openPi.1
  have k := d.wk t
  rw [isDiscrete_sub] at k
  exact (rayContr k t.newest).lam

def localAt (d : Witness B Γ (isLocal A)) (a : HasType B Γ x A) :
    Contr B Γ (rays A x) := by
  have k := Derivation.app d.typed a
  rw [Ty.isContr_sub, rays_sub, Ty.drop_inst] at k
  exact k.witness

def discreteOfLocal (d : Witness B Γ (isLocal A)) : Witness B Γ (isDiscrete A) := by
  apply discreteFromRays d.typed.regular.out.openPi.1
  intro l Δ σ x r a
  have k := d.subst r
  rw [isLocal_sub] at k
  exact localAt k a

end RSTT.Simplicial.Segal
