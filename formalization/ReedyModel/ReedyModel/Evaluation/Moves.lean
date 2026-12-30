import ReedyModel.Evaluation.Names
/-!
# Mixed substitutions on open environments
-/
namespace RSTT.Simplicial.Split.Geometry
open Ordinary Descent Transfer Transfer.Double Families
noncomputable section
universe u
variable {n m k l : Nat} {B : Base theory.bare n} {U : Base theory.bare k}
  {X W : Double.{u}} {I : Cube sig} {φ ψ : Shape I}
  {e : Assignment B m X} {e' : Assignment U l W}
  {R : Evaluation.{u}} {ρ : PSub sig n k} {σ : TSub sig k m l} {g : Hom W X}

def Reads (R : Evaluation.{u}) (e : Assignment U l W) (x : Tm sig k l)
    (v : Element admissible W) := R e x v.type ⟨v.point,rfl⟩

structure Move (R : Evaluation.{u}) (e : Assignment B m X) (e' : Assignment U l W)
    (ρ : PSub sig n k) (σ : TSub sig k m l) (g : Hom W X) : Prop where
  points : ∃ d : BaseMap B U ρ, ((snd _ _).comp e.pts).comp g =
    (substitute d).comp ((snd _ _).comp e'.pts)
  vars : ∀ i, Reads R e' (σ i) ((e.vars i).pull g)

structure Weakening (R : Evaluation.{u}) : Prop where
  var : ∀ {n m} {B : Base theory.bare n} {X : Double.{u}} (e : Assignment B m X)
    (i : Fin m), Reads R e (.var i) (e.vars i)
  shift : ∀ {n m} {B : Base theory.bare n} {X : Double.{u}} {e : Assignment B m X}
    {x v}, Reads R e x v → ∀ A : TypeOver X,
    Reads R (e.extend A) (x.ren Fin.succ) (v.pull A.projection)
  point : ∀ {n m} {B : Base theory.bare n} {X : Double.{u}} {e : Assignment B m X}
    {x v}, Reads R e x v → ∀ {I : Cube sig} (ψ : Shape I),
    Reads R (e.over ψ) (x.ps .weaken) (v.pull (fst _ _))

namespace Move
variable (r : Move R e e' ρ σ g) (w : Weakening R)
include r w

theorem extend (A : TypeOver X) :
    Move R (e.extend A) (e'.extend (A.pull g)) ρ (.lift σ) (lift A.d.p A.name g) := by
  constructor
  · obtain ⟨d,h⟩ := r.points
    exact ⟨d,congrArg (fun z => Hom.comp z (A.pull g).projection) h⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact w.var (e'.extend (A.pull g)) 0
    | succ i => exact w.shift (r.vars i) (A.pull g)

theorem over (ψ : Shape I) :
    Move R (e.over ψ) (e'.over ψ) (.lift ρ) (.ps .weaken σ) (Families.over g (geo ψ)) := by
  constructor
  · obtain ⟨d,h⟩ := r.points
    refine ⟨d.over ψ,?_⟩
    let a := (snd _ _).comp e.pts
    let b := (snd _ _).comp e'.pts
    have p := congrArg (fun f => (Families.enter B ψ).comp (Families.over f (geo ψ))) h
    have q := congrArg (fun f => Hom.comp f (Families.over b (geo ψ)))
      (substitute_enter (D := ψ) d)
    exact p.trans q.symm
  · exact fun i => w.point (r.vars i) ψ

end Move

def Substitute (R : Evaluation.{u}) :=
  ∀ {n m k l} {B : Base theory.bare n} {U : Base theory.bare k} {X W : Double.{u}}
    {e : Assignment B m X} {e' : Assignment U l W} {ρ σ g},
    Move R e e' ρ σ g → ∀ {x T t}, R e x T t →
      R e' ((x.ps ρ).sub σ) (T.pull g) (t.pull g)

theorem Named.substitute (w : Weakening R) (s : Substitute R)
    (r : Move R e e' ρ σ g) {A T} (p : Named R e A T) :
    Named R e' ((A.ps ρ).sub σ) (T.pull g) := by
  induction p generalizing k l W with
  | unit => exact .unit
  | path _ x y ih => exact .path (ih r) (s r x) (s r y)
  | pi _ _ ih jh =>
    rw [← TypeOver.pi_pull]
    exact .pi (ih r) (jh (r.extend w _))
  | sigma _ _ ih jh =>
    rw [← TypeOver.sigma_pull]
    exact .sigma (ih r) (jh (r.extend w _))
  | ext i _ x ih =>
    rw [← TypeOver.extension_pull]
    exact .ext i (ih (r.over w _)) (s (r.over w _) x)

end
end RSTT.Simplicial.Split.Geometry
