import TriangulatedModel.StrictVariables
import TriangulatedModel.ModalMap

/-!
# Flat types in strict worlds

A comparison of the two left adjoints is inserted only at the
name of a type or term. The local resolution chosen for its
display is shared by all substituted copies.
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

def name (G : World.{u}) {B : Cubes.{u}} (x : G.lock.obj ⟶ B) :
    G.obj ⟶ (read .flat).obj B :=
  (adj .flat).homEquiv _ _ (G.compare.hom ≫ x)

variable {G D : World.{u}}

theorem name_pull (f : Arr G D) {B : Cubes.{u}} (x : D.lock.obj ⟶ B) :
    G.name (under f ≫ x) = f ≫ D.name x := by
  rw [name,name,compare_under_assoc,Adjunction.homEquiv_naturality_left]

variable (G) (A : Fam G.lock)
abbrev Factor := Locked.Factor .flat (G.opened A)
variable (R : G.Factor A)

def boxTy : Fam G := Locked.boxAt .flat (G.opened A) R

def promote (a : A.Value) : (G.boxTy A R).Value :=
  Locked.introAt .flat (G.opened A) R (substitute a G.compare.hom)

def graph (a : A.Value) : Arr G (G.scope A) :=
  Locked.graph .flat (G.opened A) (substitute a G.compare.hom)

def includeAt : Arr (G.scope A) (G.extend (G.boxTy A R)) :=
  Locked.promote .flat (G.opened A) R

theorem include_trivial : trivialCofibrations _ (G.includeAt A R) :=
  Locked.promote_trivial _ _ _

theorem graph_promote (a : A.Value) :
    G.graph A a ≫ G.includeAt A R = (G.boxTy A R).graph (G.promote A R a) :=
  Locked.graph_promote _ _ _ _

theorem boxTy_pull (f : Arr D G) :
    D.boxTy (A.pull (under f)) R = (G.boxTy A R).pull f :=
  congrArg (Family.mk (G.boxTy A R).d) (name_pull f A.name)

theorem promote_pull (f : Arr D G) (a : A.Value) :
    (D.promote (A.pull (under f)) R (substitute a (under f))).val =
      f ≫ (G.promote A R a).val :=
  (congrArg (· ≫ R.i.left) (name_pull f a.val)).trans (Category.assoc _ _ _)

open RowProducts
variable (f : Arr D G)

def nameChange : Over.mk (D.name ((A.pull (under f)).name)) ⟶ Over.mk (G.name A.name) :=
  Over.homMk f (name_pull f A.name).symm

def lift : Arr (D.scope (A.pull (under f))) (G.scope A) :=
  (tensor (Locked.argument .flat A.d)).map (G.nameChange A f)

def change : Arr (D.extend (D.boxTy (A.pull (under f)) R)) (G.extend (G.boxTy A R)) :=
  (tensor R.q).map (G.nameChange A f)

@[reassoc] theorem lift_pop :
    G.lift A f ≫ G.pop A = D.pop (A.pull (under f)) ≫ f :=
  pullback.lift_fst _ _ _

@[reassoc] theorem lift_coord :
    G.lift A f ≫ Locked.coord .flat (G.opened A) =
      Locked.coord .flat (D.opened (A.pull (under f))) := pullback.lift_snd _ _ _

theorem lift_fresh :
    under (G.lift A f) ≫ (G.fresh A).val = (D.fresh (A.pull (under f))).val := by
  rw [under_scope A]
  change (𝟙 _ ≫ L.map (G.lift A f)) ≫
    ((adj .flat).homEquiv _ _).symm (Locked.coord .flat (G.opened A)) = _
  rw [Category.id_comp,← Adjunction.homEquiv_naturality_left_symm,lift_coord]
  rfl

theorem include_change :
    G.lift A f ≫ G.includeAt A R =
      D.includeAt (A.pull (under f)) R ≫ G.change A R f :=
  (inclusion R.i).naturality (G.nameChange A f)

end World
end StrictFlat
end Context
end RSTT.Triangulated
