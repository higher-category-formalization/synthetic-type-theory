import TriangulatedModel.RawMapBox
import TriangulatedModel.StrictDiscrete

/-!
# Action on a flat arrow in a cubical world

Compute the derived branch in the locked context. In particular
the value of the input variable is obtained from its actual
pairing substitution.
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

namespace BoxMap
variable (G : World.{u}) (A B : Fam G.lock)
    (f : (B.pull A.projection).Value)


abbrev box := G.boxTy A (G.choice A)
abbrev includeA := G.includeAt A (G.choice A)
abbrev after := (box G B).pull (box G A).projection
abbrev branchTy := (after G A B).pull (includeA G A)
abbrev pulled := B.pull (under (G.pop A))
abbrev pair := A.pair (under (G.pop A)) (G.fresh A)

theorem pair_pull : (B.pull A.projection).pull (pair G A) = pulled G A B := by
  rw [pull_comp,pair,Family.pair_projection]

def applied : (pulled G A B).Value :=
  ⟨pair G A ≫ f.val,by
    erw [Category.assoc,f.2]
    exact A.pair_projection_assoc _ _ B.name⟩

def promoted := (G.scope A).promote (pulled G A B) ((G.scope A).choice _) (applied G A B f)

theorem promoted_type :
    box (G.scope A) (pulled G A B) = branchTy G A B := by
  rw [branchTy,after,pull_comp]
  have e : includeA G A ≫ (box G A).projection = G.pop A :=
    G.drop_include A (G.choice A)
  rw [e]
  exact G.boxTy_pull B (G.choice B) (G.pop A)

def branch : (branchTy G A B).Value :=
  ⟨(promoted G A B f).val,(promoted G A B f).2.trans
    (by
      change (G.scope A).name (pulled G A B).name =
        includeA G A ≫ (box G A).projection ≫ (box G B).name
      rw [← Category.assoc]
      have e : includeA G A ≫ (box G A).projection = G.pop A :=
        G.drop_include A (G.choice A)
      rw [e]
      exact name_pull (G.pop A) B.name)⟩

def sectionOf : (after G A B).Value :=
  G.recBox A (G.choice A) (after G A B) (branch G A B f)

def map : (box G A).total ⟶ (box G B).total :=
  (box G B).pair (box G A).projection (sectionOf G A B f)

@[reassoc] theorem projection :
    map G A B f ≫ (box G B).projection = (box G A).projection :=
  Family.pair_projection _ _ _

@[reassoc] theorem coord :
    map G A B f ≫ (box G B).coord = (sectionOf G A B f).val :=
  Family.pair_coord _ _ _

theorem beta :
    includeA G A ≫ map G A B f ≫ (box G B).coord =
      (G.scope A).name (pair G A ≫ f.val) ≫ (G.choice B).i.left := by
  rw [coord]
  exact congrArg Subtype.val (G.recBox_beta A (G.choice A) _ (branch G A B f))

end BoxMap

end World
end StrictFlat
end Context
end RSTT.Triangulated
