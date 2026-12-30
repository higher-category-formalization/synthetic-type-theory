import FamilyTransfer.YonedaComparison.Meaning

/-!
# The open programs of RS 9.1

The formal slots are a point, a covariance witness and one input.
Their substitution into any ambient syntax recovers the actual raw
terms. The semantic assignment interprets the same formal slots in any
strict display and needs no general interpreter for the ambient context.
-/
namespace RSTT.Simplicial.Transfer.YonedaComparison
open Ordinary Families Families.Covariant Double Geometric
open Segal
universe a e w d

variable {decls : List (Arity sig)}
variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A : Ty sig n m} {P : Ty sig n (m+1)} {x y c f u g : Tm sig n m}
  {D : Double.{a}} {E : Double.{e}} {W : Double.{w}}
  {p : Hom E D} {j : Hom Families.one D}


namespace Program

def slots (i : Role) : Profile 3 := push (push (fun _ => .object : Profile 1) .covariance) i

def params (x c u : Tm sig n m) : TSub sig n 3 m :=
  Fin.cases u (Fin.cases c (fun _ => x))

def args (j : Hom Families.one D) (S : Strict p) (r : Role) (v : r.meaning p j) :
    Environment p j (slots r) :=
  Environment.extend (G := push (fun _ => .object : Profile 1) .covariance)
    (Environment.extend (G := (fun _ => .object : Profile 1)) (s := .covariance)
      (fun _ => ⟨j⟩) S) v

def assigned (C : Segal.Covariant B Γ A P) (X : HasType B Γ x A)
    (r : Role) (V : HasType B Γ u (r.ty A x P)) :
    Assigned B Γ A P (slots r) (.var 2) (params x C.proof.term u) := by
  intro i
  cases i using Fin.cases with
  | zero => exact V
  | succ i =>
    cases i using Fin.cases with
    | zero => exact C.proof.typed
    | succ i => exact X

def ev (n : Nat) (r : Role) :
    Code (slots r) (.var 2 : Tm sig n 3) (.arr .maps .value) (Segal.Yoneda.evid (.var 2)) :=
  Code.ev _ _

def yon (n : Nat) (r : Role) :
    Code (slots r) (.var 2 : Tm sig n 3) (.arr .value .maps) (Segal.Yoneda.yon (.var 1)) :=
  Code.yon _ _ _ (.var 2)

def send (n : Nat) :
    Code (slots .value) (.var 2 : Tm sig n 3) .maps (Segal.Yoneda.send (.var 1) (.var 0)) :=
  Code.send (.var 1) (.var 0)

def atId (n : Nat) :
    Code (slots .maps) (.var 2 : Tm sig n 3) .value (Segal.Yoneda.atId (.var 2) (.var 0)) :=
  .atArrow (.atBase (.var 0)) .refl

def compute (n : Nat) :
    Code (slots .value) (.var 2 : Tm sig n 3) .value
      ((Segal.Yoneda.evid (.var 2)).app ((Segal.Yoneda.yon (.var 1)).app (.var 0))) :=
  .app (ev n _) (.app (yon n _) (.var 0))

def recover (n : Nat) :
    Code (slots .maps) (.var 2 : Tm sig n 3) .maps
      ((Segal.Yoneda.yon (.var 1)).app ((Segal.Yoneda.evid (.var 2)).app (.var 0))) :=
  .app (yon n _) (.app (ev n _) (.var 0))

section Syntax

variable (C : Segal.Covariant B Γ A P) (X : HasType B Γ x A)

noncomputable def computeTyped (U : HasType B Γ u (fiberAt P x)) :
    HasType B Γ ((Segal.Yoneda.evid x).app ((Segal.Yoneda.yon C.proof.term).app u))
      (fiberAt P x) := by
  have e := (compute n).typed (σ := params x C.proof.term u) C.family X (assigned C X .value U)
  simp only [Tm.sub, Segal.Yoneda.evid_sub, Segal.Yoneda.yon_sub] at e
  exact e

noncomputable def recoverTyped (M : HasType B Γ g (Segal.Yoneda.maps A x P)) :
    HasType B Γ ((Segal.Yoneda.yon C.proof.term).app ((Segal.Yoneda.evid x).app g))
      (Segal.Yoneda.maps A x P) := by
  have e := (recover n).typed (σ := params x C.proof.term g) C.family X (assigned C X .maps M)
  simp only [Tm.sub, Segal.Yoneda.evid_sub, Segal.Yoneda.yon_sub] at e
  exact e

end Syntax

section Evaluation

variable (n : Nat) (S : Strict p)

theorem ev_run (r : Role) (v : r.meaning p j) (h : Sec p (Based.π j)) :
    ((ev n r).run p j (args j S r v) h).down = Families.Covariant.Yoneda.evaluate h :=
  Code.ev_run _ _

theorem yon_run (r : Role) (v : r.meaning p j) (a : Sec p j) :
    (yon n r).run p j (args j S r v) (ULift.up a) = Families.Covariant.Yoneda.extend S a :=
  Code.send_run (args j S r v |>.extend (s := .value) (ULift.up a))
    (.var 2 : Code (push (slots r) .value) (.var 3 : Tm sig n 4) .covariance (.var 2)) (.var 0)

theorem evalBeta (h : Sec p (Based.π j)) :
    (ev n .maps).run p j (args j S .maps h) h =
      (atId n).run p j (args j S .maps h) := rfl

theorem yonBeta (a : Sec p j) :
    (yon n .value).run p j (args j S .value (ULift.up a)) (ULift.up a) =
      (send n).run p j (args j S .value (ULift.up a)) := rfl

theorem sendAt (c f u : Tm sig n m) (a : Sec p j) {t : Hom W D}
    (d : Directed.Arrows (j.comp (Families.unique W)) t) :
    applySection (t := t) ((send n).run p j (args j S .value (ULift.up a))) d =
      (Local.run S d (a.pull (Families.unique _))
        (Local.body c f u)).down := by
  rw [← yonBeta, yon_run, Local.computes]
  exact Sec.ext (Families.Covariant.Yoneda.atTerm S a d)

end Evaluation
end Program
end RSTT.Simplicial.Transfer.YonedaComparison
