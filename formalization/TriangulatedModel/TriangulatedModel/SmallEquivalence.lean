import TriangulatedModel.Univalence
import TriangulatedModel.SmallPaths

/-!
# Small codes for maps and equivalences

The universal function display and its subfamily of equivalences
are both classified by the original universe. Although the context
of pairs of names is large, the contractibility predicate quantifies
only over the small fibers.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Universe
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
attribute [local instance] kanQuillenModelCategory

variable {B E : Cubes.{u+1}}

theorem small_eval {p : E ⟶ B} (hp : IsSmall p) : IsSmall (Identity.eval p) :=
  small_identity hp (Identity.left p) (Identity.right p) pullback.condition

theorem small_contracts {p : E ⟶ B} (hp : IsSmall p) : IsSmall (Contracts.display p) :=
  small_comp hp (small_pi (small_pullback (IsPullback.of_hasPullback p p).flip hp) (small_eval hp))

theorem small_project {p q : Over B} (hp : IsSmall p.hom) (hq : IsSmall q.hom) (f : p ⟶ q) :
    IsSmall (Fibers.project f) := by
  have s : IsSmall (Contracts.src q.hom) :=
    small_comp (small_pullback (IsPullback.of_hasPullback q.hom q.hom).flip hq) (small_eval hq)
  have a : IsSmall (Fibers.arg f) :=
    small_pullback (IsPullback.of_hasPullback f.left (Contracts.src q.hom)).flip s
  exact small_left (Fibers.arg_project f).symm (small_comp hp a)

theorem small_isEquiv {p q : Over B} (hp : IsSmall p.hom) (hq : IsSmall q.hom) (f : p ⟶ q) :
    IsSmall (Fibers.proof f) := small_pi hq (small_contracts (small_project hp hq f))

theorem small_first (x : B ⟶ U.{u}) : IsSmall (pullback.fst x generic) :=
  small_pullback (IsPullback.of_hasPullback x generic).flip small

theorem Maps.hasCode : HasCode Maps.ends.{u} := by
  have sp : IsSmall Maps.domain.{u}.hom := small_first _
  have sq : IsSmall Maps.codomain.{u}.hom := small_first _
  exact (recognized _).mpr ⟨small_pi sp (small_pullback
    (IsPullback.of_hasPullback Maps.codomain.{u}.hom Maps.domain.hom) sq), Maps.ends_fibration⟩

theorem Equivalences.witness_code : HasCode Equivalences.witness.{u} :=
  (recognized _).mpr ⟨small_isEquiv (small_first Maps.src.{u}) (small_first Maps.tgt.{u})
    Maps.opMap, Equivalences.witness_fibration⟩

theorem Equivalences.hasCode : HasCode Equivalences.display.{u} :=
  Maps.hasCode.sigma Equivalences.witness_code

namespace Equivalences

def code : Maps.pair.{u} ⟶ U.{u} := hasCode.choose

def tag : object.{u} ⟶ Total.{u} := hasCode.choose_spec.choose

theorem decodes : IsPullback tag.{u} display generic code := hasCode.choose_spec.choose_spec

theorem reindexed (x : B ⟶ Maps.pair.{u}) :
    IsPullback (pullback.snd x display ≫ tag) (pullback.fst x display) generic (x ≫ code) :=
  (IsPullback.of_hasPullback x display).flip.paste_horiz decodes

end Equivalences

end RSTT.Triangulated.Universe
