import OpenReedy.Result

/-!
# The universal assignment of a dependent telescope

The factorization proof uses a comparison only at the new argument.
Its type has already been read at the preceding coordinates. No term
exists by default at an arbitrary display.
-/
namespace RSTT.Simplicial.Split.Open
open Ordinary Transfer Transfer.Double Families Geometry
open Tagged (Elem)
noncomputable section
universe u

variable {L : Profile} {t : Table.{u} L}
  {n m k l : Nat} {B : Stage n} {U : Stage k} {X W : Double.{u}}
  {e : Env B m X} {e' : Env U l W} {ρ : PSub sig n k} {σ : TSub sig k m l}
  {g : Hom W X} {I : Cube sig}
  {Γ : Ctx sig n m} {A C : Ty sig n m} {a b : Tm sig n m} {T : FamilyAt X}
  {D : Base (language L) n}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem contents {H : Language sig} {U : Base H n} (a : IsType U Γ A) :
    Contents (@t) A := fun z => (comparison (@t)
      (Descent.Access.typeSafe a _ (fun _ => Descent.Access.dummy _) z)).2

theorem Built.tuple (u : Built (@t) B Γ e) (p : BaseMap B U ρ)
    (σ : TSub sig k m l) (v : Fin m → Elem W)
    (x : ∀ i, Eval (@t) e' (σ i) (v i))
    (a : ∀ i, Named (@t) e' (((Γ.lookup i).ps ρ).sub σ) (v i).type)
    (c : ∀ i, Contents (@t) (((Γ.lookup i).ps ρ).sub σ)) :
    ∃ g : Hom W X, Goes e e' ρ g ∧ ∀ i, (e.vars i).pull g = v i := by
  induction u with
  | nil => exact ⟨(Families.base _ (substitute p)).comp e'.pts,⟨p,rfl⟩,fun i => Fin.elim0 i⟩
  | @snoc m X Γ e A T u f ih =>
    have tail := fun i : Fin m => a i.succ
    have ct : ∀ i : Fin m, Contents (@t) ((((Γ.snoc A).lookup i.succ).ps ρ).sub σ) :=
      fun i => c i.succ
    simp only [Ctx.lookup,Fin.cases_succ,Ty.mixed,Ty.sub_comp] at tail ct
    obtain ⟨g,r,q⟩ := ih (TSub.comp .shift σ) (v ∘ Fin.succ) (fun i => x i.succ) tail ct
    have k : Reindexes (@t) e e' ρ (TSub.comp .shift σ) g := by
      refine ⟨r,?_⟩
      intro i
      rw [q]
      exact x i.succ
    have s := f.action k
    have z := a 0
    have cz : Contents (@t) ((((Γ.snoc A).lookup 0).ps ρ).sub σ) := c 0
    simp only [Ctx.lookup,Fin.cases_zero,Ty.mixed,Ty.sub_comp] at z cz
    have b : (v 0).type = T.pull g := z.unique s p.wf cz
    let F : Hom W T.total := Tagged.cwf.pair T g (v 0) b
    refine ⟨F,r,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact (v 0).recover b
    | succ i => exact q i

theorem Built.factor {f : Env B m W} (u : Built (@t) B Γ e) (v : Legal (@t) Γ f)
    {H : Language sig} {D : Base H n} (h : WF B.cube B.faces) (w : WFContext D Γ) :
    ∃ g : Hom W X, Reindexes (@t) e f Point.var Tm.var g := by
  obtain ⟨g,p,r⟩ := u.tuple (.id h) Tm.var f.vars (fun i => .var _ i)
    (fun i => by rw [Ty.ps_id,Ty.sub_id]; exact v i)
    (fun i => by rw [Ty.ps_id,Ty.sub_id]; exact contents (Derivation.var w i).regular.out)
  refine ⟨g,p,?_⟩
  intro i
  rw [r]
  exact Eval.var _ i

theorem Built.present (u : Built (@t) B Γ e) (p : BaseMap B U ρ)
    (σ : TSub sig k m l)
    (x : ∀ i, Reads (@t) e' (σ i) (((Γ.lookup i).ps ρ).sub σ))
    (c : ∀ i, Contents (@t) (((Γ.lookup i).ps ρ).sub σ)) :
    ∃ g : Hom W X, Reindexes (@t) e e' ρ σ g := by
  have y : ∀ i, ∃ v : Elem W, Eval (@t) e' (σ i) v ∧
      Named (@t) e' (((Γ.lookup i).ps ρ).sub σ) v.type := by
    intro i
    obtain ⟨T,f,s,d⟩ := x i
    exact ⟨_,d,f.atElem s⟩
  choose v r a using y
  obtain ⟨g,b,q⟩ := u.tuple p σ v r a c
  refine ⟨g,b,?_⟩
  intro i
  rw [q]
  exact r i

theorem Built.rebase (u : Built (@t) B Γ e) (p : BaseMap B U ρ) :
    ∃ (W : Double.{u}) (f : Env U m W) (g : Hom W X), Built (@t) U (Γ.ps ρ) f ∧
      Reindexes (@t) e f ρ Tm.var g := by
  induction u with
  | nil =>
    refine ⟨_,empty U,Families.base _ (substitute p),.nil,⟨p,rfl⟩,?_⟩
    exact fun i => Fin.elim0 i
  | @snoc m X Γ e A T u d ih =>
    obtain ⟨W,f,g,v,r⟩ := ih
    have read := d.action r
    rw [Ty.sub_id] at read
    refine ⟨_,_,lift T.d.p T.name g,.snoc v read,?_⟩
    have j := r.extend T
    have l : TSub.lift (Tm.var : TSub sig k m m) = Tm.var := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [l] at j
    exact j

end
end RSTT.Simplicial.Split.Open
