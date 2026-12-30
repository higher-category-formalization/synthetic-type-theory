import TriangulatedModel.StrictAgreement

/-!
# Evaluating the comparison at an arbitrary small boxed value

The left endpoint of the transported path is the term used by
the Russell elaboration graph for out. Its right endpoint is
the evaluation of the raw derived term on the same argument
after the change of resolution.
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

namespace Bridge
variable (G : World.{u+1}) (A : Fam G.lock) (h : A.d.Bounded)


abbrev argument := Locked.smallBox .flat (G.opened A) h
abbrev output := Locked.unlocked (G.opened A)
variable (x : (argument G A h).Value)

theorem graph_input : (argument G A h).graph x ≫ input G A h = 𝟙 _ :=
  Family.graph_projection _ _

theorem from_key : G.unit ≫ A.name = (output G A).name :=
  Category.assoc (η.app G.obj) G.compare.hom A.name

def readAt : (output G A).Value :=
  ⟨(argument G A h).graph x ≫ (evaluated G A h).val,by
    erw [Category.assoc,(evaluated G A h).2]
    change _ ≫ input G A h ≫ G.unit ≫ A.name = _
    rw [← Category.assoc,graph_input]
    exact (Category.id_comp (G.unit ≫ A.name)).trans (from_key G A)⟩

theorem readAt_eq :
    (readAt G A h x).val =
      (argument G A h).graph x ≫ bridge G A h ≫ (G.counit A).val := rfl

theorem readAt_intro (v : A.Value) :
    (readAt G A h (G.promote A (small A h) v)).val = G.unit ≫ v.val := by
  rw [readAt_eq,← Category.assoc]
  exact (congrArg (· ≫ (G.counit A).val) (intro G A h v)).trans (G.extract_intro A v)

theorem out_eq :
    (argument G A h).graph x ≫ (bounded G A h).val = (Locked.out (G.opened A) h x).val :=
  Family.graph_coord_assoc _ x (Locked.extract A.d h)

def termPath :
    ((output G A).identity (Locked.out (G.opened A) h x) (readAt G A h x)).Value :=
  ⟨(argument G A h).graph x ≫ (path G A h).val,by
    erw [Category.assoc,(path G A h).2]
    change _ ≫ pullback.lift _ _ _ = pullback.lift _ _ _
    apply pullback.hom_ext
    · rw [Category.assoc,pullback.lift_fst,pullback.lift_fst]
      exact out_eq G A h x
    · rw [Category.assoc,pullback.lift_snd,pullback.lift_snd]
      rfl⟩

end Bridge

end World
end StrictFlat
end Context
end RSTT.Triangulated
