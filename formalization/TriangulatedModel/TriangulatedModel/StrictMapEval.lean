import TriangulatedModel.StrictMap

/-! # Evaluating the derived action under flat -/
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

namespace BoxMap
variable (G : World.{u}) (A B : Fam G.lock)
    (f : (B.pull A.projection).Value)

variable {g a b t : ModalSTT.Raw} {ρ : Nat → Value.{u}}
    (hg : eval ρ g = .c G) (ha : eval ρ a = .t G.lock A) (hb : eval ρ b = .t G.lock B)
    (hf : eval ρ t = .m (G.lock.extend A) (B.pull A.projection) f)

include hg ha hb hf

theorem eval_map :
    eval ρ (g.mapBox a b t) =
      .m (G.extend (box G A)) (after G A B) (sectionOf G A B f) := by
  simp only [ModalSTT.Raw.mapBox,ModalSTT.Raw.afterBox,ModalSTT.Raw.mappedBranch,
    ModalSTT.Raw.mappedVar,ModalSTT.Raw.inputVar,ModalSTT.Raw.bodyType,
    ModalSTT.Raw.pull,ModalSTT.Raw.pair,ModalSTT.Raw.term,ModalSTT.Raw.drop,
    ModalSTT.Raw.fresh,ModalSTT.Raw.forget,ModalSTT.Raw.under,ModalSTT.Raw.lock,
    ModalSTT.Raw.ann,ModalSTT.Raw.ext,ModalSTT.Raw.box,ModalSTT.Raw.recBox,
    ModalSTT.Raw.introBox]
  unfold eval at *
  simp only [ModalSTT.Raw.fold_call,List.map_cons,List.map_nil,hg,ha,hb,hf,run_lock,
    run_ann,run_ext,run_box,run_pull,run_drop,run_fresh,run_forget,run_under,run_pair,run_term]
  have k : Value.m (G.scope A).lock _ (substitute f (pair G A)) =
      .m (G.scope A).lock _ (applied G A B f) := by
    apply Holds.equal
    apply holds_section
    · exact pair_pull G A B
    · rfl
  have e : Value.m (G.scope A) _ (promoted G A B f) =
      .m (G.scope A) _ (branch G A B f) := by
    apply Holds.equal
    apply holds_section
    · exact promoted_type G A B
    · rfl
  change run .recBox [_,_,_,run .introBox [_,_,Value.m (G.scope A).lock _ (substitute f (pair G A))]] = _
  rw [k,run_introBox]
  change run .recBox [_,_,_,Value.m (G.scope A) _ (promoted G A B f)] = _
  rw [e]
  exact run_recBox G A (after G A B) (branch G A B f)

end BoxMap

end World
end StrictFlat
end Context
end RSTT.Triangulated
