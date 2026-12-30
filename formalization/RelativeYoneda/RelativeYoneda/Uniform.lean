import YonedaTransfer

/-! Uniform ordinary weak function extensionality by local universes.
Choose the witness once at a generic pair of display names. -/
namespace RSTT.Simplicial.Split.External
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace Uniform
variable {X W : Double.{u}} (T : FamilyAt X) (Z : FamilyAt T.total)

theorem contr_pull (g : Hom W X) :
    Relative.contr (T.pull g) = (Relative.contr T).pull g :=
  Tagged.Ty.ext rfl (by change contract (T.forget.pull g) = (contract T.forget).pull g
                        rw [contract_eq,contract_eq,TypeOver.contractible_pull])

theorem pull (g : Hom W X) :
    Weak.formula (T.pull g) (Z.pull (lift T.d.p T.name g)) = (Weak.formula T Z).pull g := by
  unfold Weak.formula
  rw [contr_pull, Tagged.Ty.pi_pull, Tagged.Ty.pi_pull, contr_pull]
  exact Tagged.Ty.pi_pull (T.pi (Relative.contr Z))
    ((Relative.contr (T.pi Z)).pull (T.pi (Relative.contr Z)).projection) g

def generic (a b : Tagged.Tag.{u}) : Tagged.Elem (Params a.display.p b.display.V) :=
  let A : FamilyAt _ := ⟨a,proj a.display.p b.display.V⟩
  let B : FamilyAt A.total := ⟨b,ev a.display.p b.display.V⟩
  (Weak.formula A B).elem (Weak.realize A B)

def witness : Tagged.Elem X :=
  (generic T.tag Z.tag).pull (encode Z.name).map

theorem natural (g : Hom W X) :
    (witness T Z).pull g = witness (T.pull g) (Z.pull (lift T.d.p T.name g)) := by
  exact congrArg (generic T.tag Z.tag).pull (Split.name_pull Z.name g).symm

theorem genericType (a b : Tagged.Tag.{u}) (v : Hom X a.display.V)
    (l : Sec (proj a.display.p b.display.V) v) :
    ((generic a b).pull l.map).type =
      Weak.formula (Tagged.Ty.mk a v) (Tagged.Ty.mk b (decode l)) := by
  rcases l with ⟨g,rfl⟩
  let A : FamilyAt _ := ⟨a,proj a.display.p b.display.V⟩
  let B : FamilyAt A.total := ⟨b,ev a.display.p b.display.V⟩
  change (((Weak.formula A B).elem _).pull g).type = _
  rw [Tagged.Elem.type_pull,Tagged.Ty.elem_type,← pull]
  rfl

theorem typed : (witness T Z).type = Weak.formula T Z := by
  have h := genericType T.tag Z.tag T.name (encode Z.name)
  rw [decode_encode] at h
  exact h

variable {L : Profile} {t : Table.{u} L} {n m k l : Nat} {B : Stage n} {C : Stage k}
    {e : Env B m X} {e' : Env C l W} {A : Ty sig n m} {P : Ty sig n (m+1)}
    {ρ : PSub sig n k} {σ : TSub sig k m l} {g : Hom W X} {v v' : Tagged.Elem X}

/-- Evidence for the selected instance is indexed by the two raw arguments. -/
def ReadsWeak (t : Table.{u} L) (e : Env B m X) (A : Ty sig n m) (P : Ty sig n (m+1))
    (v : Tagged.Elem X) : Prop :=
  ∃ (T : FamilyAt X) (Z : FamilyAt T.total),
    Named (@t) e A T ∧ Named (@t) (e.extend T) P Z ∧ v = witness T Z

theorem ReadsWeak.named (h : WF B.cube B.faces) (r : ReadsWeak (@t) e A P v) :
    Named (@t) e (A.weakFunext P) v.type := by
  obtain ⟨T,Z,a,b,rfl⟩ := r
  rw [typed]
  exact Weak.reads h a b

theorem ReadsWeak.move (r : ReadsWeak (@t) e A P v) (d : Reindexes (@t) e e' ρ σ g) :
    ReadsWeak (@t) e' ((A.ps ρ).sub σ) ((P.ps ρ).sub σ.lift) (v.pull g) := by
  obtain ⟨T,Z,a,b,rfl⟩ := r
  exact ⟨_,_,a.action d,b.action (d.extend T),natural T Z g⟩

variable {M : Open.Model.{u} L} {D : Base (language L) n} {Γ : Ctx sig n m}

theorem ReadsWeak.unique (h : WF B.cube B.faces) (p : IsType D (Γ.snoc A) P)
    (r : ReadsWeak (@t) e A P v) (s : ReadsWeak (@t) e A P v') : v = v' := by
  obtain ⟨T,Z,a,b,rfl⟩ := r
  obtain ⟨U,Y,c,d,rfl⟩ := s
  cases a.agree c h p.regular.ctx.openCtx.2
  cases b.agree d h p
  rfl

theorem existsWeak (p : IsType D (Γ.snoc A) P) {e : Env (stage D) m X}
    (l : Legal (@M.table) Γ e) : ∃! v, ReadsWeak (@M.table) e A P v := by
  have a := p.regular.ctx.openCtx.2
  have h := a.regular.ctx.wf
  obtain ⟨T,t⟩ := (M.result a).2 l
  obtain ⟨Z,z⟩ := (M.result p).2 (l.snoc h t)
  have q : ReadsWeak (@M.table) e A P (witness T Z) := ⟨_,_,t,z,rfl⟩
  exact ⟨_,q,fun _ r => r.unique h p q⟩

theorem valid (p : IsType D (Γ.snoc A) P) : Real M D Γ (A.weakFunext P) := by
  intro X e l
  obtain ⟨v,r,_⟩ := existsWeak (M := M) p l
  exact ⟨_,r.named p.regular.ctx.wf,⟨v.asValue rfl⟩⟩

end Uniform

end
end RSTT.Simplicial.Split.External
