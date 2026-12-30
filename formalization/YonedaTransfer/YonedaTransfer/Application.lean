import YonedaTransfer.Meaning
import YonedaTransfer.Yoneda

/-! A native witness statement for every parameter diagram. -/
namespace RSTT.Simplicial.Split.External
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {L : Open.Profile} {M : Open.Model.{u} L} {n m : Nat}
  {B : Base (language L) n} {Γ : Ctx sig n m}
  {A D H K : Ty sig n m} {P : Ty sig n (m+1)} {f g x y : Tm sig n m}

open Segal.Yoneda Meaning
variable {W : Double.{u}} {e : Open.Env (stage B) m W}
  {T Y : FamilyAt W} {a : Tm sig n m}

theorem yonedaAt (c : Segal.Covariant B Γ A P) (t : HasType B Γ a A)
    (l : Legal (@M.table) Γ e) (r : Named (@M.table) e (maps A a P) T)
    (d : Named (@M.table) e (fiberAt P a) Y) :
    ∃ (s : (arr T Y).Value) (z : (arr Y T).Value),
      Eval (@M.table) e (evid a) ((arr T Y).elem s) ∧
      Eval (@M.table) e (yon c.proof.term) ((arr Y T).elem z) ∧
      Levelwise (Fibers.total (body T Y s)) ∧ Levelwise (Fibers.total (body Y T z)) := by
  have h := t.regular.ctx.wf
  let F := evaluation c.family t
  let G := yonTyped c t
  obtain ⟨s,i⟩ := Reads.atName ((M.result F).2 l) h F.regular.out (.pi r (d.shift h T))
  obtain ⟨z,j⟩ := Reads.atName ((M.result G).2 l) h G.regular.out (.pi d (r.shift h Y))
  let q := Proof.both M c t none
  exact ⟨s,z,i,j,Meaning.weak l F (c.family.instantiate t.regular.ctx t) r d i q.1,
    Meaning.weak l G (form c.family t) d r j q.2⟩

namespace Input
variable (I : Input.{u}) (h : IsReedyLeftFibration (map I.p))
abbrev dA : IsType ground ctx shiftA := carrierForm.wk cf
abbrev pointed := ctx.snoc shiftA
abbrev v := dA.newest
abbrev pv := givenCov.wk dA
abbrev funTy := maps (shiftA.sub TSub.shift) (.var 0) (shiftP.sub (TSub.lift TSub.shift))
abbrev funForm : IsType ground pointed funTy := form pv.family v

def atPoint (x : Hom W I.X) :=
  supply (T := I.baseTy W) (I.env h (Split.forget W)) ⟨x,rfl⟩

theorem atPointLegal (x : Hom W I.X) :
    Legal (@I.model.table) pointed (I.atPoint h x) :=
  extendInput (M := I.model) WF.nil (I.legal h _) (I.baseName _ _ _ WF.nil) ⟨x,rfl⟩

theorem atPointName (x : Hom W I.X) :
    Named (@I.model.table) (I.atPoint h x)
      (fiberAt (shiftP.sub (TSub.lift TSub.shift)) (.var 0)) (I.atMap x) :=
  I.familyName _ _ _ WF.nil ⟨x,rfl⟩ (.var _ 0)

theorem transfer (x : Hom W I.X) :
    ∃ T : FamilyAt W, Named (@I.model.table) (I.atPoint h x) funTy T ∧
      ∃ (s : (arr T (I.atMap x)).Value) (z : (arr (I.atMap x) T).Value),
        Eval (@I.model.table) (I.atPoint h x) (evid (.var 0)) ((arr T (I.atMap x)).elem s) ∧
        Eval (@I.model.table) (I.atPoint h x) (yon pv.proof.term) ((arr (I.atMap x) T).elem z) ∧
        Levelwise (Fibers.total (body T (I.atMap x) s)) ∧
        Levelwise (Fibers.total (body (I.atMap x) T z)) := by
  obtain ⟨T,r⟩ := (I.model.result funForm).2 (I.atPointLegal h x)
  exact ⟨T,r,yonedaAt pv v (I.atPointLegal h x) r (I.atPointName h x)⟩

end Input

end
end RSTT.Simplicial.Split.External
