import ModalSTT.Extract
import TriangulatedModel.StrictSoundness

/-!
# The derived flat counit and substitution of open signatures

The branch of the raw eliminator is the newest flat variable
followed by the key. Its computation is the concrete counit of
the cubical adjunction on the local parameter object.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory


namespace Context
open ModeAction
namespace StrictFlat

namespace World
open RSTT.ModalSTT
set_option maxRecDepth 4500
set_option maxHeartbeats 1100000

variable (G : World.{u}) (A : Fam G.lock)

theorem forget_name {B : Cubes.{u}} (x : G.lock.obj ⟶ B) :
    G.name x ≫ (ModeAction.change Locked.accessFlat).app B = G.unit ≫ x :=
  (ModeAction.transpose (Γ := G.obj) Locked.accessFlat (G.compare.hom ≫ x)).symm.trans
    (Category.assoc (η.app G.obj) G.compare.hom x).symm

theorem name_fresh :
    (G.scope A).name (G.fresh A).val = Locked.coord .flat (G.opened A) := by
  change (adj .flat).homEquiv _ _ (𝟙 _ ≫
    ((adj .flat).homEquiv _ _).symm (Locked.coord .flat (G.opened A))) = _
  rw [Category.id_comp,Equiv.apply_symm_apply]

abbrev motive := (A.pull G.unit).pull (G.boxTy A (G.choice A)).projection

theorem target_eq :
    (A.pull (under (G.pop A))).pull (G.scope A).unit =
      (G.motive A).pull (G.includeAt A (G.choice A)) := by
  rw [motive,pull_comp,pull_comp,drop_include,pull_comp,natural]

def variableAt : ((G.motive A).pull (G.includeAt A (G.choice A))).Value :=
  ⟨(G.scope A).unit ≫ (G.fresh A).val,
    (substitute (G.fresh A) (G.scope A).unit).2.trans
      (by
        change _ ≫ under (G.pop A) ≫ A.name = _ ≫ (G.boxTy A (G.choice A)).projection ≫ G.unit ≫ A.name
        rw [← Category.assoc,natural,Category.assoc,← Category.assoc (G.includeAt A (G.choice A)),drop_include])⟩

def counit : (G.motive A).Value := G.recBox A (G.choice A) (G.motive A) (G.variableAt A)

theorem extract_include :
    G.includeAt A (G.choice A) ≫ (G.counit A).val =
      Locked.coord .flat (G.opened A) ≫ (ModeAction.change Locked.accessFlat).app A.d.E := by
  have e := congrArg Subtype.val (G.recBox_beta A (G.choice A) (G.motive A) (G.variableAt A))
  refine e.trans ?_
  rw [← G.name_fresh]
  exact ((G.scope A).forget_name (G.fresh A).val).symm

theorem extract_intro (x : A.Value) :
    (G.boxTy A (G.choice A)).graph (G.promote A (G.choice A) x) ≫ (G.counit A).val =
      G.unit ≫ x.val := by
  rw [← graph_promote,Category.assoc,extract_include,← Category.assoc]
  have e : G.graph A x ≫ Locked.coord .flat (G.opened A) = G.name x.val :=
    Locked.graph_coord .flat (G.opened A) (substitute x G.compare.hom)
  rw [e,forget_name]

theorem eval_extract {g a : ModalSTT.Raw} {ρ : Nat → Value.{u}}
    (hg : eval ρ g = .c G) (ha : eval ρ a = .t G.lock A) :
    eval ρ (ModalSTT.Raw.extract g a) =
      .m (G.extend (G.boxTy A (G.choice A))) (G.motive A) (G.counit A) := by
  simp only [ModalSTT.Raw.extract,ModalSTT.Raw.target,ModalSTT.Raw.read,ModalSTT.Raw.recBox,ModalSTT.Raw.term,ModalSTT.Raw.key,ModalSTT.Raw.ann,
    ModalSTT.Raw.ext,ModalSTT.Raw.drop,ModalSTT.Raw.under,ModalSTT.Raw.forget,ModalSTT.Raw.lock,ModalSTT.Raw.box,ModalSTT.Raw.fresh,ModalSTT.Raw.pull]
  unfold eval at *
  simp only [ModalSTT.Raw.fold_call,List.map_cons,List.map_nil,hg,ha,run_key,run_box,run_ext,
    run_pull,run_drop,run_lock,run_ann,run_fresh,run_forget,run_under,run_term]
  have e : Value.m (G.scope A) _ (substitute (G.fresh A) (G.scope A).unit) =
      .m (G.scope A) _ (G.variableAt A) := by
    apply Holds.equal
    apply holds_section
    · exact G.target_eq A
    · rfl
  rw [e]
  exact run_recBox G A (G.motive A) (G.variableAt A)

end World
end StrictFlat
end Context
end RSTT.Triangulated
