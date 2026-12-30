import OpenReedy.Factor

/-!
# Equality of maps on a face and comparison of declared families

A comparison in the syntactic base implies equality in the geometric
base. For symbol congruence only the left fibers are known initially.
Jointness of the parameter telescope lets us compare each next argument
after establishing equality of its input types.
-/
namespace RSTT.Simplicial.Split.Open
open Ordinary Transfer Transfer.Double Families Geometry
open Tagged (Elem)
noncomputable section
universe u

open Descent Classifying
variable {L : Profile} {t : Table.{u} L}
  {n m k l : Nat} {B : Stage n} {U : Stage k} {X W : Double.{u}}
  {e : Env B m X} {e' : Env U l W} {ρ : PSub sig n k} {σ : TSub sig k m l}
  {g : Hom W X} {I : Cube sig}
  {Γ : Ctx sig n m} {A C : Ty sig n m} {a b : Tm sig n m} {T : FamilyAt X}
  {D : Base (language L) n}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

def forgetBase {E : Base (language L) k} (p : BaseMap D E ρ) :
    BaseMap (stage D) (stage E) ρ := ⟨p.typed,p.wf,p.faces⟩

theorem stages_eq {E : Base (language L) (n+1)} {s r}
    (q : PointComparison D s r E) :
    substitute (forgetBase q.left) = substitute (forgetBase q.right) := by
  have h : Holds D (.eq s r) := by cases q <;> assumption
  apply Hom.ext; intro k l z
  apply Subtype.ext; funext i
  cases i using Fin.cases with
  | zero => exact trueAt (B := stage D) z h
  | succ i => rfl

def groundAt (L : Profile) : Ground (language L) (Split.split admissible.{u}) where
  ob D := Geometry.base (stage D)
  act f := Families.base _ (substitute (forgetBase f))
  proof _ _ := rfl
  unit _ := rfl
  comp f g := by
    have h := substitute_comp (forgetBase f) (forgetBase g)
    exact congrArg (Families.base _) h
  point d := congrArg (Families.base _) (stages_eq d)

theorem Goes.change {E : Base (language L) k} {η : PSub sig n k}
    {e : Env (stage D) m X} {f : Env (stage E) l W}
    (q : BaseEq D E ρ η) (r : Goes e f ρ g) : Goes e f η g := by
  obtain ⟨b,h⟩ := r
  have p := (groundAt.{u} L).agree q q.action.left q.action.right
  refine ⟨forgetBase q.action.right,h.trans ?_⟩
  exact congrArg (fun a => (snd _ _).comp (Hom.comp a f.pts)) p

namespace Result
variable {R : Arity sig} {i : Nat} {α β : PSub sig R.n n} {x y : TSub sig n R.m m}

theorem symbolF (ok : Admissible (@t)) (a : L[i]? = some R) (_ : WFContext D Γ)
    (p : BaseMap (arityBase (language L) R) D α)
    (d : ∀ j, HasType D Γ (x j) (inputType R α x j))
    (w : Result (@t) D Γ .ctx)
    (b : ∀ j, Result (@t) D Γ (.tm (x j) (inputType R α x j))) :
    Result (@t) D Γ (.ty (.symbol i α x)) := by
  refine ⟨w.1,?_⟩
  intro X e h
  obtain ⟨g,r,v⟩ := (ok a).present (e' := e) (forgetBase p) x
    (fun j => (b j).2 h) (fun j => contents (d j).regular.out)
  exact ⟨_,.symbol a r v⟩

theorem symbolEq (ok : Admissible (@t)) (wfR : WF R.cube R.faces) (a : L[i]? = some R)
    (u : IsType D Γ (.symbol i α x)) (_ : IsType D Γ (.symbol i β y))
    (q : BaseEq (arityBase (language L) R) D α β)
    (d : ∀ j, TmEq D Γ (x j) (y j) (inputType R α x j))
    (l : Result (@t) D Γ (.ty (.symbol i α x)))
    (r : Result (@t) D Γ (.ty (.symbol i β y)))
    (b : ∀ j, Result (@t) D Γ (.eq (x j) (y j) (inputType R α x j))) :
    Result (@t) D Γ (.te (.symbol i α x) (.symbol i β y)) := by
  refine ⟨l.1,?_⟩
  intro X e h
  obtain ⟨T,f⟩ := l.2 h
  obtain ⟨Z,k⟩ := r.2 h
  obtain ⟨g,rfl,p,v⟩ := f.slot a
  obtain ⟨g',rfl,p',v'⟩ := k.slot a
  have m : Reindexes (@t) (t a).args e α x g := ⟨p,v⟩
  have wf := u.regular.ctx.wf
  have base : Goes (t a).args e β g := Goes.change q p
  have eq : g = g' := by
    apply (t a).joint (base.unique p')
    intro j l
    have c := (d j).regular
    have z := ((ok a).legal wfR j).action m
    obtain ⟨s,readX,readY⟩ := Agrees.atName ((b j).2 h) wf c.out.1 z
    have e₁ := (v j).agree readX wf (Tagged.Ty.elem_type _ s).symm c.out.2.1
    have e₂ := (v' j).agree readY wf (l.symm.trans (Tagged.Ty.elem_type _ s).symm) c.out.2.2
    exact e₁.trans e₂.symm
  cases eq
  exact ⟨_,f,k⟩

end Result
end
end RSTT.Simplicial.Split.Open
