import ReedyModel.Evaluation.Compute

/-!
# Generalized elements of the evaluated context

A tuple of variable readings with the right dependent names gives
a map into the context object. In particular every legal assignment
factors through the generic one. No type or term equality from the
object theory is needed for this construction.
-/
namespace RSTT.Simplicial.Split.Geometry.Graph
open Ordinary Descent Classifying Transfer Transfer.Double Families
open Coordinates (family sectionAt)
noncomputable section
universe u
variable {R : Evaluation.{u}} (h : Graph R)
  {n m l : Nat} {B : Base theory.bare n} {Γ : Ctx sig n m}
  {X : Double.{u}} {e : Assignment B l X}

theorem tuple {m} {Γ : Ctx sig n m} (w : WFContext B Γ)
    (σ : TSub sig n m l) (v : Fin m → Element admissible X)
    (r : ∀ i, Reads R e (σ i) (v i))
    (t : ∀ i, Named R e ((Γ.lookup i).sub σ) (v i).type) :
    ∃ g : Hom X (h.reader.env (Coordinates.fiber w)).space,
      (h.atEnv (Coordinates.fiber w)).pts.comp g = e.pts ∧
      ∀ i, ((h.atEnv (Coordinates.fiber w)).vars i).pull g = v i :=
  match m, Γ, w with
  | _, _, .nil _ => ⟨e.pts,rfl,fun i => Fin.elim0 i⟩
  | _, _, .snoc u d => by
    have tail := fun i => t (Fin.succ i)
    simp only [Ctx.lookup,Fin.cases_succ,Ty.sub_comp] at tail
    obtain ⟨g,p,q⟩ := tuple u (TSub.comp .shift σ) (v ∘ Fin.succ) (fun i => r i.succ) tail
    let a := family u d
    have f : Move R (h.atEnv (Coordinates.fiber u)) e Point.var (TSub.comp .shift σ) g := by
      constructor
      · refine ⟨.id u.wf,?_⟩
        exact congrArg (fun z => Hom.comp (snd _ _) z) p
      · intro i
        rw [q]
        exact r i.succ
    have s := (h.typeName a).substitute h.toWeakening h.sub f
    erw [Ty.ps_id a.expr] at s
    have k := t 0
    simp only [Ctx.lookup,Fin.cases_zero,Ty.sub_comp] at k
    have z := Named.unique h.unique k s
    let b := Split.model.pair (h.reader.typeAt a) g (v 0) z
    have j : (h.reader.typeAt a).projection.comp b = g := Split.model.p_pair _ _ _ z
    refine ⟨b,(congrArg (Hom.comp (h.atEnv (Coordinates.fiber u)).pts) j).trans p,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact Split.model.q_pair _ _ _ z
    | succ i =>
      exact (congrArg (Element.pull ((h.atEnv (Coordinates.fiber u)).vars i)) j).trans (q i)

theorem factor {e : Assignment B m X} (w : WFContext B Γ) (d : Legal R Γ e) :
    ∃ g : Hom X (h.reader.env (Coordinates.fiber w)).space,
      Move R (h.atEnv (Coordinates.fiber w)) e Point.var Tm.var g := by
  have q := h.tuple (e := e) w Tm.var e.vars (h.var e) (fun i => by rw [Ty.sub_id]; exact d i)
  obtain ⟨g,p,r⟩ := q
  refine ⟨g,⟨.id w.wf,congrArg (fun z => Hom.comp (snd _ _) z) p⟩,?_⟩
  intro i
  rw [r]
  exact h.var e i

end
end RSTT.Simplicial.Split.Geometry.Graph
