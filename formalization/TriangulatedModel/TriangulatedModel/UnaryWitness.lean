import TriangulatedModel.UnarySite

/-!
# One A6 application for all unary comparisons

The domain varies in the next universe. The comparison is
classified in the lower universe. Its decoded display passes
every flat test and hence has a section, even relative to
prescribed values along a monomorphism.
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

namespace Unary
open Universe.Split


variable (X : Cubes.{u+1})

abbrev lawName := predicateCode (generic X)
abbrev family := decode (lawName X)

def bodyName : ((universeType X).pull (site X).projection).Value :=
  ⟨(lawName X).val,terminalIsTerminal.hom_ext _ _⟩

def validFn : ((site X).pi ((universeType X).pull (site X).projection)).Value :=
  (site X).lam _ (bodyName X)

theorem valid_beta (z : (site X).Value) :
    ((site X).app _ (validFn X) z).val = (site X).graph z ≫ (lawName X).val := by
  rw [validFn, Family.app_beta]
  rfl

theorem decoded_trivial : trivialFibrations _ (family X).projection := by
  let D := predicate (generic X)
  let e := D.comparison (predicate_small (generic X))
  have w : (family X).projection = e.inv ≫ D.projection := by
    apply (cancel_epi e.hom).mp
    rw [e.hom_inv_id_assoc]
    exact D.comparison_projection _
  rw [w]
  obtain ⟨a,b⟩ := (mem_trivialFibrations_iff _).mp (predicate_trivial (generic X))
  exact (mem_trivialFibrations_iff _).mpr ⟨inferInstance,inferInstance⟩

variable [IsFibrant X]

local instance site_fibrant : IsFibrant (site X).total := (site X).total_fibrant

theorem tests : World.Closed.covers (family X) := by
  have := (family X).total_fibrant
  exact (World.Closed.iterated_iff _).mp
    ((mem_trivialFibrations_iff _).mp (decoded_trivial X)).2

def sectionTerm : (family X).Value := by
  exact (World.Closed.inhabit _ (tests X)).some

def uniform : ((site X).pi (family X)).Value :=
  (site X).lam _ (sectionTerm X)

theorem beta (z : (site X).Value) :
    (site X).app _ (uniform X) z = substitute (sectionTerm X) ((site X).graph z) :=
  (site X).app_beta _ _ _

theorem relative {Y : Cubes.{u+1}} (k : Y ⟶ (site X).total) [Mono k]
    (v : ((family X).pull k).Value) :
    ∃ t : ((site X).pi (family X)).Value,
      substitute ((site X).body _ t) k = v := by
  obtain ⟨w,e⟩ := World.Closed.extend _ (tests X) k v
  exact ⟨(site X).lam _ w,by rw [Family.beta,e]⟩

end Unary
end StrictFlat
end Context
end RSTT.Triangulated
