import OpenReedy.Graph

/-!
# Mixed change of parameters

The weakening and full substitution arguments use the same induction.
First instantiate it with the graph of variables. Then the result itself
supplies the three weakening operations for arbitrary terms.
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

theorem Goes.comp {i j : Nat} {D : Stage i} {Z : Double.{u}} {f : Env D j Z}
    {θ : PSub sig i n} {r : Hom X Z} (p : Goes f e θ r) (q : Goes e e' ρ g) :
    Goes f e' (PSub.comp θ ρ) (r.comp g) := by
  obtain ⟨u,h⟩ := p
  obtain ⟨v,k⟩ := q
  refine ⟨u.comp v,?_⟩
  rw [substitute_comp]
  exact (congrArg (fun a => Hom.comp a g) h).trans (congrArg (substitute u).comp k)

theorem Goes.unique (p : Goes e e' ρ g) {f : Hom W X} (q : Goes e e' ρ f) :
    e.pts.comp g = e.pts.comp f := by
  obtain ⟨u,h⟩ := p
  obtain ⟨v,k⟩ := q
  apply Hom.ext
  intro i j z
  exact Prod.ext ((show ∀ a b : PUnit.{u+1}, a = b from fun _ _ => Subsingleton.elim _ _) _ _) (Hom.at (h.trans k.symm) z)

structure Mode (t : Table.{u} L) where
  rel : ∀ {n m : Nat} {B : Stage n} {X : Double.{u}}, Env B m X → Tm sig n m → Elem X → Prop
  read : ∀ {n m : Nat} {B : Stage n} {X : Double.{u}} {e : Env B m X} {x v},
    rel e x v → Eval (@t) e x v
  var : ∀ {n m : Nat} {B : Stage n} {X : Double.{u}} (e : Env B m X) (i : Fin m),
    rel e (.var i) (e.vars i)
  shift : ∀ {n m : Nat} {B : Stage n} {X : Double.{u}} {e : Env B m X} {x v},
    WF B.cube B.faces → rel e x v → ∀ T : FamilyAt X,
    rel (e.extend T) (x.ren Fin.succ) (v.pull T.projection)
  point : ∀ {n m : Nat} {B : Stage n} {X : Double.{u}} {e : Env B m X} {x v},
    WF B.cube B.faces → rel e x v → ∀ {I : Cube sig} (ψ : Shape I),
    rel (e.over ψ) (x.ps .weaken) (v.pull (fst _ _))
  face : ∀ {n m : Nat} {B : Stage n} {X : Double.{u}} {e : Env B m X} {x v p},
    WF B.cube B.faces → Form B.cube p → rel e x v →
    rel (e.faceAt p) x (v.pull (inc e.pts p))

def varMode (t : Table.{u} L) : Mode t where
  rel e x v := ∃ i, x = .var i ∧ v = e.vars i
  read := by rintro _ _ _ _ _ _ _ ⟨i,rfl,rfl⟩; exact .var _ _
  var _ i := ⟨i,rfl,rfl⟩
  shift := by rintro _ _ _ _ _ _ _ _ ⟨i,rfl,rfl⟩ T; exact ⟨i.succ,rfl,rfl⟩
  point := by rintro _ _ _ _ _ _ _ _ ⟨i,rfl,rfl⟩ _ _; exact ⟨i,rfl,rfl⟩
  face := by rintro _ _ _ _ _ _ _ _ _ _ ⟨i,rfl,rfl⟩; exact ⟨i,rfl,rfl⟩

structure Move (M : Mode t) (e : Env B m X) (e' : Env U l W)
    (ρ : PSub sig n k) (σ : TSub sig k m l) (g : Hom W X) : Prop where
  points : Goes e e' ρ g
  vars : ∀ i, M.rel e' (σ i) ((e.vars i).pull g)

namespace Move
variable {M : Mode t} (r : Move M e e' ρ σ g)
include r
theorem wf : WF U.cube U.faces := r.points.elim fun d _ => d.wf

theorem extend (A : FamilyAt X) :
    Move M (e.extend A) (e'.extend (A.pull g)) ρ (.lift σ) (lift A.d.p A.name g) := by
  constructor
  · obtain ⟨d,h⟩ := r.points
    exact ⟨d,congrArg (fun z => Hom.comp z (A.pull g).projection) h⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact M.var (e'.extend (A.pull g)) 0
    | succ i => exact M.shift r.wf (r.vars i) (A.pull g)

theorem over (ψ : Shape I) :
    Move M (e.over ψ) (e'.over ψ) (.lift ρ) (.ps .weaken σ) (Families.over g (geo ψ)) := by
  constructor
  · obtain ⟨d,h⟩ := r.points
    refine ⟨d.over ψ,?_⟩
    let b := (snd _ _).comp e'.pts
    have p := congrArg (fun f => (Families.enter B ψ).comp (Families.over f (geo ψ))) h
    have q := congrArg (fun f => Hom.comp f (Families.over b (geo ψ)))
      (substitute_enter (D := ψ) d)
    exact p.trans q.symm
  · exact fun i => M.point r.wf (r.vars i) ψ

end Move

def Substitute (t : Table.{u} L) : Prop :=
  ∀ {n m k l : Nat} {B : Stage n} {U : Stage k} {X W : Double.{u}}
    {e : Env B m X} {e' : Env U l W} {ρ : PSub sig n k} {σ : TSub sig k m l}
    {g : Hom W X} {a v}, Eval (@t) e a v → Goes e e' ρ g →
    (∀ j, Eval (@t) e' (σ j) ((e.vars j).pull g)) →
    Eval (@t) e' ((a.ps ρ).sub σ) (v.pull g)
end
end RSTT.Simplicial.Split.Open
