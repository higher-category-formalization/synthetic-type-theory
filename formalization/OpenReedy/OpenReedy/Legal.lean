import OpenReedy.Determinacy
import TaggedFamilies.Comprehension

/-!
# Ordinary telescopes over open simplicial stages

A generic environment is built one comprehension at a time. Its
ordinary variables are actual sections in the corresponding fibers.
A legal assignment can instead be over any test diagram.
-/
namespace RSTT.Simplicial.Split.Open
open Ordinary Transfer Transfer.Double Families Geometry
open Tagged (Elem)
noncomputable section
universe u

abbrev language (L : Profile) : Language sig := ⟨theory,L⟩

def stage {L : Profile} {n : Nat} (D : Base (language L) n) : Stage n :=
  ⟨D.cube,D.faces⟩

variable {L : Profile} {t : Table.{u} L}
  {n m k l : Nat} {B : Stage n} {U : Stage k} {X W : Double.{u}}
  {e : Env B m X} {e' : Env U l W} {ρ : PSub sig n k} {σ : TSub sig k m l}
  {g : Hom W X} {I : Cube sig}
  {Γ : Ctx sig n m} {A C : Ty sig n m} {a b : Tm sig n m} {T : FamilyAt X}
  {D : Base (language L) n}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
def Legal (t : Table.{u} L) (Γ : Ctx sig n m) (e : Env B m X) : Prop :=
  ∀ i, Named (@t) e (Γ.lookup i) (e.vars i).type

def empty (B : Stage n) : Env B 0 (Geometry.base.{u} B) :=
  ⟨.id _,Fin.elim0⟩

inductive Built (t : Table.{u} L) (B : Stage n) :
    {m : Nat} → {X : Double.{u}} → Ctx sig n m → Env B m X → Prop where
  | nil : Built (@t) B .nil (empty B)
  | snoc {m : Nat} {X : Double.{u}} {Γ : Ctx sig n m} {e : Env B m X} {A T} :
      Built (@t) B Γ e → Named (@t) e A T → Built (@t) B (Γ.snoc A) (e.extend T)

def Available (t : Table.{u} L) (B : Stage n) (Γ : Ctx sig n m) :=
  ∃ (X : Double.{u}) (e : Env B m X), Built (@t) B Γ e

def Admissible (t : Table.{u} L) :=
  ∀ {i : Nat} {R : Arity sig} (a : L[i]? = some R),
    Built (@t) (arityBase theory.bare R) R.tel (t a).args

abbrev Reindexes (t : Table.{u} L) (e : Env B m X) (e' : Env U l W) :=
  Move (termMode (@t)) e e'

theorem Named.shift (x : Named (@t) e A T) (h : WF B.cube B.faces) (Z : FamilyAt X) :
    Named (@t) (e.extend Z) (A.sub .shift) (T.pull Z.projection) := by
  have r : Reindexes (@t) e (e.extend Z) Point.var .shift Z.projection :=
    ⟨⟨.id h,rfl⟩,fun i => Eval.var _ i.succ⟩
  have u := x.action r
  rw [Ty.ps_id] at u
  exact u

theorem Legal.snoc (d : Legal (@t) Γ e) (h : WF B.cube B.faces) (x : Named (@t) e A T) :
    Legal (@t) (Γ.snoc A) (e.extend T) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    change Named (@t) (e.extend T) (A.sub .shift) T.newest.type
    rw [T.newest_type]
    exact x.shift h T
  | succ i => exact (d i).shift h T

theorem Legal.over (d : Legal (@t) Γ e) (h : WF B.cube B.faces) (ψ : Shape I) :
    Legal (@t) (Γ.ps .weaken) (e.over ψ) := by
  intro i
  have r : Reindexes (@t) e (e.over ψ) .weaken Tm.var (fst _ _) :=
    ⟨⟨.enter h ψ,rfl⟩,fun j => Eval.var _ j⟩
  have k := (d i).action r
  rw [Ty.sub_id] at k
  rw [Ctx.lookup_ps]
  exact k

theorem Named.face {p} (x : Named (@t) e A T) (h : WF B.cube B.faces) (f : Form B.cube p) :
    Named (@t) (e.faceAt p) A (T.pull (inc e.pts p)) := by
  have b : BaseMap B (B.add p) Point.var := ⟨.id _,h.cons f,fun _ i => by
    rw [Tope.subst_id]
    exact bySlot (h.cons f) (.there i)⟩
  have r : Reindexes (@t) e (e.faceAt p) Point.var Tm.var (inc e.pts p) :=
    ⟨⟨b,rfl⟩,fun i => Eval.var _ i⟩
  have k := x.action r
  rw [Ty.ps_id,Ty.sub_id] at k
  exact k

theorem Legal.face {p} (d : Legal (@t) Γ e) (h : WF B.cube B.faces) (f : Form B.cube p) :
    Legal (@t) Γ (e.faceAt p) := fun i => (d i).face h f

theorem Named.boundary {φ ψ : Shape I} {P Z} (h : WF B.cube B.faces)
    (i : Shape.Inclusion theory φ ψ) (d : Named (@t) (e.over ψ) P Z) :
    Named (@t) (e.over φ) P (Z.pull (Families.base X (embed i))) := by
  have r : Reindexes (@t) (e.over ψ) (e.over φ) Point.var Tm.var (Families.base X (embed i)) := by
    refine ⟨⟨.restrict h i,?_⟩,fun j => Eval.var _ j⟩
    apply Hom.ext; intro m k z
    apply Subtype.ext; funext j
    cases j using Fin.cases <;> rfl
  have k := d.action r
  rw [Ty.ps_id,Ty.sub_id] at k
  exact k

theorem Built.legal (x : Built (@t) B Γ e) (h : WF B.cube B.faces) : Legal (@t) Γ e := by
  induction x with
  | nil => exact fun i => Fin.elim0 i
  | snoc _ a ih => exact ih.snoc h a

theorem Built.joint (x : Built (@t) B Γ e) : e.Joint := by
  induction x with
  | nil => exact Env.joint_nil _
  | snoc _ _ ih => exact Env.joint_extend ih _

theorem Named.inst {P Z} (h : WF B.cube B.faces) (c : Named (@t) (e.extend T) P Z)
    {s : T.Value} (r : Eval (@t) e a (T.elem s)) :
    Named (@t) e (P.sub (.one a)) (Z.pull (graph s)) := by
  have p : Reindexes (@t) (e.extend T) e Point.var (.one a) (graph s) := by
    refine ⟨⟨.id h,rfl⟩,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact r
    | succ j => exact Eval.var _ j
  have k := c.action p
  rw [Ty.ps_id] at k
  exact k

end
end RSTT.Simplicial.Split.Open
