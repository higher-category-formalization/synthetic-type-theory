import TriangulatedModel.Fibrant

/-!
# Successive universes

For each level u, both the generic display and the terminal map of the
universe are classified at level u+1. Pasting the former square computes
the meaning of every raised code. Both squares use actual maps in the
diagram category and are ordinary pullbacks (DU, Definition 4.6).
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Universe.Cumulative
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
attribute [local instance] kanQuillenModelCategory

theorem up_terminal : PreservesLimitsOfShape (Discrete PEmpty.{1}) upFunctor.{u} := by
  have : PreservesLimitsOfShape (Discrete PEmpty.{1}) SSet.uliftFunctor.{u+1,u} := by
    unfold SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance
  unfold upFunctor SmallTest.raise
  infer_instance

theorem up_fibrant (X : Cubes.{u}) [h : IsFibrant X] : IsFibrant (upFunctor.obj X) := by
  have := up_terminal.{u}
  exact (isFibrant_iff_of_isTerminal (upFunctor.map (terminal.from X))
    (isLimitOfHasTerminalOfPreservesLimit upFunctor)).mpr ((up_fibration _).mpr h)

theorem classify_raised {E B : Cubes.{u+1}} (p : E ⟶ B) [h : Fibration p] :
    ∃ (a : upFunctor.obj B ⟶ U.{u+1}) (k : upFunctor.obj E ⟶ Total.{u+1}),
      IsPullback k (upFunctor.map p) generic a :=
  (recognized _).mpr ⟨small_of_cells _ (small_up E),(up_fibration _).mpr h⟩

theorem display :
    ∃ (a : upFunctor.obj U.{u} ⟶ U.{u+1}) (k : upFunctor.obj Total.{u} ⟶ Total.{u+1}),
      IsPullback k (upFunctor.map generic) generic a := by
  have := fibration.{u}
  exact classify_raised generic

def inclusion : upFunctor.obj U.{u} ⟶ U.{u+1} := display.choose

def inclusionTotal : upFunctor.obj Total.{u} ⟶ Total.{u+1} := display.choose_spec.choose

theorem inclusion_pullback :
    IsPullback inclusionTotal.{u} (upFunctor.map generic) generic inclusion :=
  display.choose_spec.choose_spec

theorem classify_universe :
    ∃ (a : ⊤_ Cubes.{u+2} ⟶ U.{u+1}) (k : upFunctor.obj U.{u} ⟶ Total.{u+1}),
      IsPullback k (terminal.from _) generic a := by
  have := fibrant.{u}
  exact (recognized _).mpr ⟨small_of_cells _ (small_up _),up_fibrant _⟩

def universeCode : ⊤_ Cubes.{u+2} ⟶ U.{u+1} := classify_universe.choose

def universeTag : upFunctor.obj U.{u} ⟶ Total.{u+1} := classify_universe.choose_spec.choose

theorem universe_pullback :
    IsPullback universeTag.{u} (terminal.from _) generic universeCode :=
  classify_universe.choose_spec.choose_spec

variable {E X Y : Cubes.{u+1}}

def promote (a : X ⟶ U.{u}) : upFunctor.obj X ⟶ U.{u+1} :=
  upFunctor.map a ≫ inclusion

theorem promote_comp (a : X ⟶ U.{u}) (f : Y ⟶ X) :
    promote (f ≫ a) = upFunctor.map f ≫ promote a := by
  rw [promote,promote,Functor.map_comp,Category.assoc]

theorem promote_pullback {a : X ⟶ U.{u}} {k : E ⟶ Total.{u}} {p : E ⟶ X}
    (s : IsPullback k p generic a) :
    IsPullback (upFunctor.map k ≫ inclusionTotal) (upFunctor.map p) generic (promote a) := by
  have := up_pullbacks.{u+1}
  exact (s.map upFunctor).paste_horiz inclusion_pullback

def decodeIso (a : X ⟶ U.{u}) :
    upFunctor.obj (pullback a generic) ≅ pullback (promote a) generic :=
  (promote_pullback (IsPullback.of_hasPullback a generic).flip).flip.isoPullback

@[reassoc] theorem decodeIso_fst (a : X ⟶ U.{u}) :
    (decodeIso a).hom ≫ pullback.fst (promote a) generic = upFunctor.map (pullback.fst a generic) :=
  (promote_pullback (IsPullback.of_hasPullback a generic).flip).flip.isoPullback_hom_fst

@[reassoc] theorem decodeIso_snd (a : X ⟶ U.{u}) :
    (decodeIso a).hom ≫ pullback.snd (promote a) generic =
      upFunctor.map (pullback.snd a generic) ≫ inclusionTotal :=
  (promote_pullback (IsPullback.of_hasPullback a generic).flip).flip.isoPullback_hom_snd

/-- Reindexing on displayed elements for an arbitrary commuting triangle of codes. -/
def reindex {a : X ⟶ U.{u}} {b : Y ⟶ U.{u}} (f : Y ⟶ X) (w : f ≫ a = b) :
    pullback b generic ⟶ pullback a generic :=
  pullback.lift (pullback.fst b generic ≫ f) (pullback.snd b generic)
    (by rw [Category.assoc,w,pullback.condition])

@[reassoc] theorem reindex_fst {a : X ⟶ U.{u}} {b : Y ⟶ U.{u}} (f : Y ⟶ X) (w : f ≫ a = b) :
    reindex f w ≫ pullback.fst a generic = pullback.fst b generic ≫ f :=
  pullback.lift_fst _ _ _

@[reassoc] theorem reindex_snd {a : X ⟶ U.{u}} {b : Y ⟶ U.{u}} (f : Y ⟶ X) (w : f ≫ a = b) :
    reindex f w ≫ pullback.snd a generic = pullback.snd b generic :=
  pullback.lift_snd _ _ _

theorem decodeIso_natural {a : X ⟶ U.{u}} {b : Y ⟶ U.{u}} (f : Y ⟶ X) (w : f ≫ a = b) :
    upFunctor.map (reindex f w) ≫ (decodeIso a).hom =
      (decodeIso b).hom ≫ reindex (a := promote a) (b := promote b) (upFunctor.map f)
        (by rw [← promote_comp,w]) := by
  apply pullback.hom_ext
  · rw [Category.assoc,decodeIso_fst,Category.assoc,reindex_fst,decodeIso_fst_assoc,
      ← Functor.map_comp,reindex_fst,Functor.map_comp]
  · rw [Category.assoc,decodeIso_snd,Category.assoc,reindex_snd,decodeIso_snd,
      ← Category.assoc,← Functor.map_comp,reindex_snd]

end RSTT.Triangulated.Universe.Cumulative
