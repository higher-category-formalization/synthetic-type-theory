import TriangulatedModel.ModeCoherence
import TriangulatedModel.FlatOut

/-!
# Strict flat worlds

The id/flat syntax has literal equations for locking twice and
for substitution under two locks. Keep a single lock on the
underlying context and record whether it has already been taken.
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

abbrev L := ModeAction.lock.{u} .flat
abbrev η : (𝟭 Cubes.{u}) ⟶ L := key Locked.accessFlat
abbrev multiply : L.{u} ⋙ L ≅ L := compLock .flat .flat

theorem key_eq :
    η.{u} = (colimConstAdj : (colim : Cubes.{u} ⥤ SSet.{u}) ⊣ constant).unit :=
  lock_thin Locked.accessFlat _ _

instance key_epi (X : Cubes.{u}) : Epi (η.app X) := by
  rw [key_eq,NatTrans.epi_iff_epi_app]
  intro j
  change Epi (colimit.ι X j)
  constructor
  intro Y f g e
  apply colimit.hom_ext
  intro k
  let a : j.unop ⟶ k.unop := show j.unop.points →o k.unop.points from
    ⟨fun _ => Interval.origin _,fun _ _ _ => le_rfl⟩
  rw [← colimit.w X a.op,Category.assoc,e,Category.assoc]

theorem left_unit (X : Cubes.{u}) :
    η.app (L.obj X) ≫ multiply.hom.app X = 𝟙 _ := by
  have e : Functor.whiskerLeft L.{u} η ≫ multiply.hom = 𝟙 L :=
    lock_thin (LICS.Mode.refl .flat) _ _
  exact NatTrans.congr_app e X

structure World where
  base : Cubes.{u}
  fixed : Bool

namespace World

def live (X : Cubes.{u}) : World := ⟨X,false⟩
def lock (G : World.{u}) : World := ⟨G.base,true⟩
def obj (G : World.{u}) : Cubes.{u} := if G.fixed then L.obj G.base else G.base
abbrev Arr (G D : World.{u}) := G.obj ⟶ D.obj

variable {G D Z : World.{u}}

def compare (G : World.{u}) : L.obj G.obj ≅ G.lock.obj := by
  rcases G with ⟨X,b⟩
  cases b
  · exact Iso.refl _
  · exact multiply.app X

def unit (G : World.{u}) : Arr G G.lock := η.app G.obj ≫ G.compare.hom

instance (G : World.{u}) : Epi G.unit := by unfold unit;infer_instance

def under (f : Arr G D) : Arr G.lock D.lock :=
  G.compare.inv ≫ L.map f ≫ D.compare.hom

theorem lock_twice (G : World.{u}) : G.lock.lock = G.lock := rfl

theorem unit_locked (G : World.{u}) : G.lock.unit = 𝟙 G.lock.obj :=
  left_unit G.base

theorem natural (f : Arr G D) : G.unit ≫ under f = f ≫ D.unit := by
  rw [unit,under,Category.assoc,Iso.hom_inv_id_assoc,← Category.assoc,
    ← η.naturality,Category.assoc]
  rfl

theorem under_id (G : World.{u}) : under (G := G) (D := G) (𝟙 G.obj) = 𝟙 _ := by
  rw [under,L.map_id,Category.id_comp,Iso.inv_hom_id]

theorem under_comp (f : Arr G D) (k : Arr D Z) :
    under (G := G) (D := Z) (f ≫ k) = under f ≫ under k := by
  rw [under,under,under,Functor.map_comp,Category.assoc,Category.assoc,Category.assoc,
    Iso.hom_inv_id_assoc]

theorem under_twice (f : Arr G D) : under (G := G.lock) (D := D.lock) (under f) = under f := by
  have e := natural (G := G.lock) (D := D.lock) (under f)
  rw [unit_locked,unit_locked,Category.id_comp,Category.comp_id] at e
  exact e

theorem under_key (G : World.{u}) :
    under (G := G) (D := G.lock) G.unit = 𝟙 G.lock.obj := by
  apply (cancel_epi G.unit).mp
  rw [natural,unit_locked]

end World
end StrictFlat
end Context
end RSTT.Triangulated
