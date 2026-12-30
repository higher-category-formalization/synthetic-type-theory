import ModalSTT.Extract
import ModalSTT.Soundness
import CoreComparison

/-! Compare an *evaluated raw term* with the core projection.
Restriction to the generic context of an arbitrary fibrant parameter
recovers the actual counit, including its action on the unit. -/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Transfer.Reedy RSTT.Simplicial.Families RSTT.Simplicial.Split
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4800

namespace World
open Lock Rules OpenCodes.Geometry

open RSTT.ModalSTT

variable (G : World.{u}) (A : Fam G.lock)

def motive : Fam (G.extend (G.boxTy A)) :=
  (A.pull G.unit).pull (proj (G.boxTy A))

def variableAt : Val ((G.motive A).pull (G.includeAt A)) :=
  ⟨(G.fresh A).map.comp (G.scope A).unit, by
    refine (congrArg (fun f => Hom.comp f (G.scope A).unit) (G.fresh A).lies).trans ?_
    exact congrArg A.name.comp (unit_natural (pop (G:=G) A))⟩

def counit : Val (G.motive A) := G.recBox A (G.motive A) (G.variableAt A)

theorem counit_intro :
    (G.counit A).map.comp (G.includeAt A) =
      (OpenCodes.Geometry.forget A.d.E).comp (Sec.var (flatMap A.d.p) (G.name A.name)).map := by
  refine (congrArg Sec.map (G.recBox_beta A (G.motive A) (G.variableAt A))).trans ?_
  change (G.fresh A).map.comp (G.scope A).unit = _
  rw [← forget_name]
  unfold fresh
  rw [name_back]; rfl

theorem eval_extract {g a} {ρ : Nat → Value.{u}}
    (hg : eval ρ g = .c G) (ha : eval ρ a = .t G.lock A) :
    eval ρ (Raw.extract g a) = .m (G.extend (G.boxTy A)) (G.motive A) (G.counit A) := by
  simp only [Raw.extract,Raw.target,Raw.read,Raw.recBox,Raw.term,Raw.key,Raw.ann,
    Raw.ext,Raw.drop,Raw.under,Raw.forget,Raw.lock,Raw.box,Raw.fresh,Raw.pull]
  unfold eval at *
  simp only [Raw.fold_call,List.map_cons,List.map_nil,hg,ha,run_key,run_box,run_ext,
    run_pull,run_drop,run_lock,run_ann,run_fresh,run_forget,run_under,run_term]
  have e := unit_natural (pop (G:=G) A)
  have f : Value.m (G.scope A)
      ((A.pull (freeze (pop (G:=G) A))).pull (G.scope A).unit)
      ((G.fresh A).pull (G.scope A).unit) =
    .m (G.scope A) ((G.motive A).pull (G.includeAt A)) (G.variableAt A) :=
    (holds_section (congrArg A.name.comp e) rfl).equal
  rw [f]
  exact run_recBox G A (G.motive A) (G.variableAt A)

/-- Interpreting a signature substitution requires no choice of a typing proof. -/
theorem eval_subst (ρ : Nat → Value.{u}) (σ : Nat → Raw) (x : Raw) :
    eval ρ (Raw.subst σ x) = eval (eval ρ ∘ σ) x := by
  refine Raw.rec (motive_1 := fun t =>
    eval ρ (Raw.subst σ t) = eval (eval ρ ∘ σ) t)
    (motive_2 := fun xs => (xs.map (Raw.subst σ)).map (eval ρ) =
      xs.map (eval (eval ρ ∘ σ))) (fun _ => rfl) ?_ rfl
    (fun _ _ hx hs => congrArg₂ List.cons hx hs) x
  intro o xs ih
  unfold Raw.subst eval at *
  rw [Raw.fold_call, Raw.fold_call, Raw.fold_call, ih]

theorem restrict {th ψ : ModalTheory} {σ : Nat → Raw} {ρ : Nat → Value.{u}}
    (s : Interprets th ψ σ) (h : Models ψ ρ) : Models th (eval ρ ∘ σ) := by
  intro j hj
  have e := sound h (s j hj)
  cases j <;> simp only [Fact.map,eval_subst] at e ⊢ <;> exact e

variable (X : Double.{u}) (hx : Fib (terminalMap X))

def parameter : Fam empty.lock :=
  ⟨⟨_,_,terminalMap X,hx⟩,terminalMap _⟩

def resolution : Flat X := correction (parameter X hx).d

def sectionOf (Y : Double.{u}) (p : Hom Y unitObject.{u}) :
    Hom Y (Sec.context p (empty.name (parameter X hx).name)) :=
  Sec.extend (terminalMap Y) ⟨Hom.id _,rfl⟩

def actual : Hom (resolution X hx).total X :=
  (empty.counit (parameter X hx)).map.comp (sectionOf X hx _ (resolution X hx).drop)

theorem actual_beta : (actual X hx).comp (resolution X hx).unit =
    OpenCodes.Geometry.forget X := by
  have e := empty.counit_intro (parameter X hx)
  exact congrArg (fun f => Hom.comp f (sectionOf X hx (flat X) (terminalMap _))) e

open RSTT.FlatComparison HigherToposTheory
theorem actual_core (h : IsCompleteSegalSpaceSpec (Reedy.obj X)) :
    simplicialGeometricWeakEquivalences
      (coreLift (ResolvedCore.space (resolution X hx)) (map (actual X hx))) :=
  ResolvedCore.induced (resolution X hx) h (actual_beta X hx)

end World
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved
