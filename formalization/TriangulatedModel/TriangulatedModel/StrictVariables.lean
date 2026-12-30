import TriangulatedModel.StrictWorld

/-!
# Flat annotated comprehension with strictly idempotent worlds

The canonical comparison with the ordinary left adjoint only
changes names. Its inverse cancels in the locked substitution law.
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

abbrev Fam (G : World.{u}) := Family G.obj
def opened (G : World.{u}) (A : Fam G.lock) := A.pull G.compare.hom
def scope (G : World.{u}) (A : Fam G.lock) : World :=
  live (Locked.total .flat (opened G A))
def extend (G : World.{u}) (A : Fam G) : World := live A.total
def pop (G : World.{u}) (A : Fam G.lock) : Arr (G.scope A) G :=
  Locked.projection .flat (G.opened A)

variable {G D Z : World.{u}}

@[reassoc] theorem compare_under (f : Arr G D) :
    G.compare.hom ≫ under f = L.map f ≫ D.compare.hom := by
  rw [under,Iso.hom_inv_id_assoc]

theorem opened_pull (f : Arr G D) (A : Fam D.lock) :
    G.opened (A.pull (under f)) = Locked.subst .flat (D.opened A) f := by
  apply congrArg (Family.mk A.d)
  exact compare_under_assoc f A.name

theorem under_scope (A : Fam D.lock) (f : Arr G (D.scope A)) :
    under f = G.compare.inv ≫ L.map f := Category.assoc _ _ _ |>.symm.trans (Category.comp_id _)

def fresh (G : World.{u}) (A : Fam G.lock) : (A.pull (under (G.pop A))).Value :=
  ⟨(Locked.newest .flat (G.opened A)).val,by
    refine (Locked.newest .flat (G.opened A)).2.trans ?_
    change L.map (G.pop A) ≫ G.compare.hom ≫ A.name = under (G.pop A) ≫ A.name
    rw [under]
    change _ = (𝟙 _ ≫ _ ≫ _) ≫ _
    rw [Category.id_comp,Category.assoc]⟩

def openVal (f : Arr G D) (A : Fam D.lock) (x : (A.pull (under f)).Value) :
    ((D.opened A).pull (L.map f)).Value :=
  ⟨G.compare.hom ≫ x.val,by
    erw [Category.assoc,x.2]
    exact compare_under_assoc f A.name⟩

def bind (f : Arr G D) (A : Fam D.lock) (x : (A.pull (under f)).Value) : Arr G (D.scope A) :=
  Locked.pair .flat (D.opened A) f (openVal f A x)

@[reassoc] theorem bind_pop (f : Arr G D) (A : Fam D.lock) (x : (A.pull (under f)).Value) :
    bind f A x ≫ D.pop A = f := Locked.pair_projection _ _ _ _

@[reassoc] theorem bind_fresh (f : Arr G D) (A : Fam D.lock) (x : (A.pull (under f)).Value) :
    under (bind f A x) ≫ (D.fresh A).val = x.val := by
  rw [under_scope A,Category.assoc]
  exact (congrArg (G.compare.inv ≫ ·)
    (Locked.pair_newest .flat (D.opened A) f (openVal f A x))).trans
      (G.compare.inv_hom_id_assoc _)

theorem scope_ext (A : Fam D.lock) {f g : Arr G (D.scope A)}
    (p : f ≫ D.pop A = g ≫ D.pop A)
    (t : under f ≫ (D.fresh A).val = under g ≫ (D.fresh A).val) : f = g := by
  apply Locked.ext .flat (D.opened A) p
  rw [under_scope A,under_scope A,Category.assoc,Category.assoc] at t
  exact (cancel_epi G.compare.inv).mp t

def extract (A : Fam D.lock) (f : Arr G (D.scope A)) :
    (A.pull (under (G := G) (D := D) (f ≫ D.pop A))).Value :=
  ⟨under f ≫ (D.fresh A).val,by
    erw [Category.assoc,(D.fresh A).2]
    change _ ≫ _ ≫ _ = under (G := G) (D := D) (f ≫ D.pop A) ≫ _
    rw [under_comp f,Category.assoc]⟩

theorem eta (A : Fam D.lock) (f : Arr G (D.scope A)) :
    bind (G := G) (D := D) (f ≫ D.pop A) A (extract A f) = f :=
  scope_ext A (bind_pop _ _ _) (bind_fresh _ _ _)

end World
end StrictFlat
end Context
end RSTT.Triangulated
