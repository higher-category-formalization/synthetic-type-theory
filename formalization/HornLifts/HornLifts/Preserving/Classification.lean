import HornLifts.Preserving.Images
import HornLifts.Preserving.Equivalence

/-! External classification on the non-full diagram space. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts.Diagrams
open Higher MarkedSSet
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1400
set_option maxHeartbeats 145000

variable {B X Y Z K : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {r : Z ⟶ B}

open MonoidalClosed Straightening
attribute [local instance] funCat_quasicategory preserving_quasicategory

variable (B : SSet.{u}) (K : SSet.{u+1})

/-- Simultaneous classification including transformations and all higher cells. -/
def classifyDiagrams :
    (ihom K).obj (FunCat B) ⟶ (allowedDiagrams B.op K).toSSet :=
  (ihom K).map (unstraighten B) ≫ (diagramIso B.op K).hom

theorem classifyDiagrams_equiv :
    SimplicialMap.IsCategoricalEquivalence (classifyDiagrams B K) :=
  ((unstraighten_equiv B).functorSimplicialSet_postcomp K).comp (.of_isIso _)

theorem classifyDiagrams_forget :
    classifyDiagrams B K ≫ (allowedDiagrams B.op K).ι =
      (ihom K).map (unstraightenFunctor B ≫ toSlice B) := by
  rw [classifyDiagrams,Category.assoc,diagram_inclusion,← Functor.map_comp,
    unstraighten_factor]

/-- The classified diagram lies in the non-full slice. The equivalence
relating it to the given object is itself taken in that slice. -/
def Represents {B : SSet.{u}} {K : SSet.{u+1}}
    (f : K ⟶ slice B.op) (d : K ⟶ FunCat B) : Prop :=
  ∃ g : K ⟶ preserving B.op, g ≫ forgetToSlice B.op = f ∧ AreHomotopic (d ≫ unstraighten B) g

variable {B K} {f : K ⟶ slice B.op} {d d' : K ⟶ FunCat B}

theorem represents_iff (f : K ⟶ slice B.op) :
    (∃ d : K ⟶ FunCat B, Represents f d) ↔ Allowed f := by
  refine Iff.trans ?_ (diagram_iff f)
  constructor
  · rintro ⟨_,g,h,_⟩
    exact ⟨g,h,fun y hy => (cancel_mono _).mp (hy.trans h.symm)⟩
  · rintro ⟨g,rfl,_⟩
    refine ⟨g ≫ straighten B, g, rfl, ?_⟩
    simpa only [Category.assoc,Category.comp_id] using (inverse B).2.comp_left g

theorem Represents.unique (h : Represents f d) (h' : Represents f d') :
    AreHomotopic d d' := by
  obtain ⟨g,hg,hd⟩ := h
  obtain ⟨g',hg',hd'⟩ := h'
  have q := (cancel_mono _).mp (hg.trans hg'.symm)
  subst g'
  have unit (d : K ⟶ FunCat B) : AreHomotopic ((d ≫ unstraighten B) ≫ straighten B) d := by
    simpa only [Category.assoc,Category.comp_id] using (inverse B).1.comp_left d
  exact (unit d).symm.trans
    (((hd.trans hd'.symm).comp_right (straighten B)).trans (unit d'))

theorem Represents.precomp {L : SSet.{u+1}} (h : Represents f d) (i : L ⟶ K) :
    Represents (i ≫ f) (i ≫ d) := by
  obtain ⟨g,rfl,hd⟩ := h
  exact ⟨i ≫ g, Category.assoc .., by simpa only [Category.assoc] using hd.comp_left i⟩

/-- Reindexing of the representing diagram is computed by precomposition on the base. -/
theorem Represents.reindex {T : SSet.{u}} (h : Represents f d) (t : T ⟶ B) :
    ∃ g : K ⟶ preserving B.op, g ≫ forgetToSlice B.op = f ∧
      Represents (g ≫ preservingPullback t ≫ forgetToSlice T.op) (d ≫ Straightening.restrict t) := by
  obtain ⟨g,rfl,hd⟩ := h
  refine ⟨g,rfl,g ≫ preservingPullback t, Category.assoc .., ?_⟩
  have a := (pullback_unstraighten t).symm.comp_left d
  have b := hd.comp_right (preservingPullback t)
  rw [Category.assoc] at b ⊢
  exact a.trans b

end RSTT.Grothendieck.HornLifts.Diagrams
