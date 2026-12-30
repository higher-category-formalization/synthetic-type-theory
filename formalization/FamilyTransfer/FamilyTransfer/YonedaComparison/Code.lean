import FamilyTransfer.YonedaComparison.Action

/-!
# Global functions, represented sections and elements

The syntax index records the distinguished point separately from the
ordinary variable profile. A map of families is introduced at the two
dependent binders of the generic based arrow. The local computation
is supplied as a checked spine.
-/
namespace RSTT.Simplicial.Transfer.YonedaComparison
open Ordinary Families Families.Covariant Double Geometric
open Segal
universe a e w d

variable {decls : List (Arity sig)}
variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A : Ty sig n m} {P : Ty sig n (m+1)}
  {D : Double.{a}} {E : Double.{e}} {W : Double.{w}}
  {p : Hom E D} {j : Hom Families.one D}

inductive Role where
  | object | covariance | maps | value | loop | component
  | arr (s t : Role)

def Role.ty (A : Ty sig n m) (x : Tm sig n m) (P : Ty sig n (m+1)) : Role → Ty sig n m
  | .object => A
  | .covariance => isCovariant A P
  | .maps => Segal.Yoneda.maps A x P
  | .value => fiberAt P x
  | .loop => hom A x x
  | .component => (hom A x x).arrow (fiberAt P x)
  | .arr i j => (i.ty A x P).arrow (j.ty A x P)

theorem Role.ty_sub (i : Role) (A : Ty sig n m) (x : Tm sig n m)
    (P : Ty sig n (m+1)) (σ : TSub sig n m l) :
    (i.ty A x P).sub σ = i.ty (A.sub σ) (x.sub σ) (P.sub (TSub.lift σ)) := by
  induction i with
  | arr i j e h => rw [ty, Ty.arrow_sub, e, h]; rfl
  | _ => simp only [ty, isCovariant_sub, Segal.Yoneda.maps_sub, fiberAt, Ty.inst_sub,
                    hom_sub, Ty.arrow_sub]

noncomputable def Role.form (i : Role) (T : IsType B (Γ.snoc A) P) (X : HasType B Γ x A) :
    IsType B Γ (i.ty A x P) := by
  induction i with
  | object => exact X.regular.out
  | covariance => exact covarianceForm T
  | maps => exact Segal.Yoneda.form T X
  | value => exact T.instantiate X.regular.ctx X
  | loop => exact homForm X X
  | component => exact (homForm X X).arr (T.instantiate X.regular.ctx X)
  | arr _ _ e h => exact e.arr h

abbrev Profile (m : Nat) := Fin m → Role
def push (G : Profile m) (i : Role) : Profile (m+1) := Fin.cases i G

inductive Code : {m : Nat} → Profile m → Tm sig n m → Role → Tm sig n m → Type where
  | var {m : Nat} {G : Profile m} {base : Tm sig n m} (i : Fin m) : Code G base (G i) (.var i)
  | lam {m : Nat} {G : Profile m} {base : Tm sig n m} {r s t} : Code (push G r) (base.sub TSub.shift) s t →
      Code G base (.arr r s) (.lam t)
  | app {m : Nat} {G : Profile m} {base : Tm sig n m} {r s} {f u : Tm sig n m} : Code G base (.arr r s) f → Code G base r u →
      Code G base s (.app f u)
  | refl {m : Nat} {G : Profile m} {base : Tm sig n m} : Code G base .loop (identity base)
  | atBase {m : Nat} {G : Profile m} {base : Tm sig n m} {g : Tm sig n m} : Code G base .maps g → Code G base .component (.app g base)
  | atArrow {m : Nat} {G : Profile m} {base : Tm sig n m} {g f : Tm sig n m} : Code G base .component g → Code G base .loop f →
      Code G base .value (.app g f)
  | abstractPair {m : Nat} {G : Profile m} {base : Tm sig n m} {c u : Tm sig n m} {t} : Code G base .covariance c → Code G base .value u →
      Local.Code ((c.sub TSub.shift).sub TSub.shift) (.var 0)
        ((u.sub TSub.shift).sub TSub.shift) .target t →
      Code G base .maps (.lam (.lam t))

variable {G : Profile l} {base : Tm sig n l} {σ : TSub sig n l m}

def Assigned (B : Base (Language.mk theory decls) n) (Γ : Ctx sig n m) (A : Ty sig n m)
    (P : Ty sig n (m+1)) (G : Profile l) (base : Tm sig n l) (σ : TSub sig n l m) :=
  ∀ i, HasType B Γ (σ i) ((G i).ty A (base.sub σ) P)

def Assigned.under (h : Assigned B Γ A P G base σ) (i : Role)
    (t : IsType B Γ (i.ty A (base.sub σ) P)) :
    Assigned B (Γ.snoc (i.ty A (base.sub σ) P)) (A.sub TSub.shift)
      (P.sub (TSub.lift TSub.shift)) (push G i) (base.sub TSub.shift) (TSub.lift σ) := by
  intro j
  rw [Tm.shift_sub, ← Role.ty_sub]
  cases j using Fin.cases with
  | zero => exact t.newest
  | succ j =>
    change HasType _ _ ((σ j).ren Fin.succ) _
    rw [Tm.shift_eq]
    exact (h j).wk t

/-- Actual Foundation derivations, under arbitrary ordinary instantiations
of the formal variables. No interpretation is consulted here. -/
noncomputable def Code.typed {k : Role} {t : Tm sig n l} (d : Code G base k t)
    (T : IsType B (Γ.snoc A) P) (X : HasType B Γ (base.sub σ) A)
    (h : Assigned B Γ A P G base σ) : HasType B Γ (t.sub σ) (k.ty A (base.sub σ) P) := by
  induction d generalizing m with
  | var i => exact h i
  | @lam _ _ _ r s b _ ih =>
    let a := r.form T X
    have z := X.wk a
    rw [Judgment.sub, ← Tm.shift_sub] at z
    have q := ih (familyWk T a) z (h.under r a)
    rw [Tm.shift_sub, ← Role.ty_sub] at q
    exact .lam a q
  | @app _ _ _ _ _ _ _ _ _ f u => exact (f T X h).applyArrow (u T X h)
  | refl => rw [identity_sub]; exact (idEdge X).arrow
  | @atBase _ _ _ _ _ g => exact Segal.Yoneda.mapAt (g T X h) X
  | @atArrow _ _ _ _ _ _ _ g f => exact (g T X h).applyArrow (f T X h)
  | @abstractPair _ _ _ c u t _ _ e C U =>
    rw [Local.raw e]
    change HasType _ _ ((Segal.Yoneda.send c u).sub _) _
    rw [Segal.Yoneda.send_sub]
    exact Segal.Yoneda.sendTyped ⟨T,(C T X h).witness⟩ X (U T X h)

end RSTT.Simplicial.Transfer.YonedaComparison
