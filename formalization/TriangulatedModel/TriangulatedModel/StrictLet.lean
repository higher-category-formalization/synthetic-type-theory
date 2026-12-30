import TriangulatedModel.StrictBox

/-!
# Elimination from an ordinary flat type in strict worlds

A single lifting problem over the display classifies all its
substitutions. The chosen section is stable under any change of
the source world.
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

variable (G : World.{u}) (A : Fam G.lock) (R : G.Factor A)

theorem drop_include : G.includeAt A R ≫ (G.boxTy A R).projection = G.pop A :=
  Locked.promote_fst _ _ _

def idArg (a : A.Value) : (A.pull (under (G := G) (D := G) (𝟙 G.obj))).Value :=
  ⟨a.val,a.2.trans (by
    change A.name = under (G := G) (D := G) (𝟙 G.obj) ≫ _
    rw [under_id,Category.id_comp])⟩

theorem box_at (a : A.Value) :
    bind (G := G) (D := G) (𝟙 G.obj) A (G.idArg A a) ≫ G.includeAt A R =
      (G.boxTy A R).graph (G.promote A R a) := by
  refine Eq.trans (congrArg (· ≫ G.includeAt A R) ?_) (G.graph_promote A R a)
  apply (Locked.square .flat (G.opened A)).hom_ext
  · exact (Locked.pair_coord _ _ _ _).trans (Locked.graph_coord .flat (G.opened A) (substitute a G.compare.hom)).symm
  · exact (bind_pop _ _ _).trans (Locked.graph_projection _ _ _).symm

open RowProducts
variable (C : Fam (G.extend (G.boxTy A R))) (b : (C.pull (G.includeAt A R)).Value)

theorem square : CommSq b.val ((inclusion R.i).app (Over.mk (G.name A.name))) C.d.p C.name := ⟨b.2⟩

def recBox : C.Value :=
  ⟨solve R.i C.d.p (x := Over.mk (G.name A.name)) (a := b.val) (c := C.name)
      (G.square A R C b) (Locked.Mapping.trivial .flat (G.opened A) R),
    solve_bottom R.i C.d.p (x := Over.mk (G.name A.name)) (a := b.val) (c := C.name)
      (G.square A R C b) (Locked.Mapping.trivial .flat (G.opened A) R)⟩

theorem recBox_beta :
    substitute (G.recBox A R C b) (G.includeAt A R) = b :=
  Subtype.ext (solve_top R.i C.d.p (x := Over.mk (G.name A.name)) (a := b.val) (c := C.name)
      (G.square A R C b) (Locked.Mapping.trivial .flat (G.opened A) R))

variable {D : World.{u}} (f : Arr D G)

def branch :
    ((C.pull (G.change A R f)).pull (D.includeAt (A.pull (under f)) R)).Value :=
  ⟨G.lift A f ≫ b.val,by
    erw [Category.assoc,b.2]
    exact (G.include_change A R f |> fun h =>
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ C.name) h).trans (Category.assoc _ _ _)))⟩

theorem recBox_pull :
    D.recBox (A.pull (under f)) R (C.pull (G.change A R f)) (G.branch A R C b f) =
      substitute (G.recBox A R C b) (G.change A R f) := by
  apply Subtype.ext
  exact solve_subst R.i C.d.p (x := Over.mk (G.name A.name)) (a := b.val) (c := C.name)
    (G.square A R C b) (G.nameChange A f)
    (a' := (G.branch A R C b f).val) (c' := (C.pull (G.change A R f)).name)
    (D.square (A.pull (under f)) R _ (G.branch A R C b f)) rfl rfl
    (Locked.Mapping.trivial .flat (G.opened A) R)

end World
end StrictFlat
end Context
end RSTT.Triangulated
