import TriangulatedModel.FlatDetection

/-!
# A universal comparison proposition

Use the two coordinates on the interval square. The subobject
where they are comparable is a vertically discrete fibration. All
the comparability tests in arbitrary contexts are its pullbacks.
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


open MonoidalCategory CartesianMonoidalCategory

namespace Simplicial

abbrev squareBase := interval.{u} ⊗ interval
abbrev face (P : Shape) := {t : Interval.Value.{u} P × Interval.Value.{u} P // Comparable t.1 t.2}

private theorem mono_reindex {P Q : Shape} (f : Q ⟶ P) :
    Monotone (Interval.reindex.{u} f) :=
  fun _ _ h z => h ((show Q.points →o P.points from f) z)

def faces : Sets.{u} where
  obj P := face P.unop
  map f := ↾fun t => ⟨(Interval.reindex f.unop t.val.1,Interval.reindex f.unop t.val.2),
    t.property.imp (fun h => mono_reindex f.unop h) (fun h => mono_reindex f.unop h)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev regionType := vertical.obj faces.{u}
def faceMap : faces.{u} ⟶ Interval.names ⊗ Interval.names where
  app _ := ↾fun t => t.val
  naturality := by intros; rfl

abbrev regionMap : regionType.{u} ⟶ squareBase := vertical.map faceMap

instance region_mono : Mono regionMap.{u} := by
  rw [NatTrans.mono_iff_mono_app]
  intro P
  rw [NatTrans.mono_iff_mono_app]
  exact fun d => (mono_iff_injective _).mpr Subtype.val_injective

theorem region_fib : Fibration regionMap.{u} := vertical_fibration _
theorem square_fibrant : IsFibrant squareBase.{u} :=
  vertical_fibrant (Interval.names ⊗ Interval.names)

variable {A B C : Cubes.{u}} {k : A ⟶ B} {l : A ⟶ regionType} {x : B ⟶ squareBase}

theorem pulled (s : IsPullback l k regionMap x) :
    Covers k (x ≫ fst _ _) (x ≫ snd _ _) := by
  intro P d y
  have h := (s.app P).app d
  constructor
  · rintro ⟨z,rfl⟩
    have w : ((l.app P).app d z).val = (x.app P).app d ((k.app P).app d z) := by
      have r := ConcreteCategory.congr_hom h.w z
      exact r
    change Comparable (P := P.unop) ((x.app P).app d ((k.app P).app d z)).1
      ((x.app P).app d ((k.app P).app d z)).2
    rw [← w]
    exact ((l.app P).app d z).property
  · intro e
    obtain ⟨z,_,w⟩ := Types.exists_of_isPullback h ⟨(x.app P).app d y,e⟩ y rfl
    exact ⟨z,w⟩

variable {i j : B ⟶ interval} (c : Covers k i j)

def name (c : Covers k i j) : A ⟶ regionType where
  app P :=
    { app := fun d => ↾fun v =>
        ⟨((i.app P).app d ((k.app P).app d v),(j.app P).app d ((k.app P).app d v)),
          (c _ _ _).mp ⟨v,rfl⟩⟩
      naturality := by
        intro d e f
        apply ConcreteCategory.hom_ext
        intro v
        have eq := ConcreteCategory.congr_hom (((k ≫ lift i j).app P).naturality f) v
        exact Subtype.ext eq }
  naturality := by
    intro P Q f
    ext d v
    have eq := ConcreteCategory.congr_hom (NatTrans.congr_app ((k ≫ lift i j).naturality f) d) v
    exact Subtype.ext eq

theorem presentation [Mono k] (c : Covers k i j) :
    IsPullback (name c) k regionMap (lift i j) := by
  apply IsPullback.of_forall_isPullback_app
  intro P
  apply IsPullback.of_forall_isPullback_app
  intro d
  rw [Types.isPullback_iff]
  refine ⟨rfl,fun x y h => (mono_iff_injective _).mp
    ((NatTrans.mono_iff_mono_app _).mp
      ((NatTrans.mono_iff_mono_app _).mp ‹Mono k› P) d) h.2,?_⟩
  intro v y e
  have h : Comparable (P := P.unop) ((i.app P).app d y) ((j.app P).app d y) := by
    have e' : v.val = ((i.app P).app d y,(j.app P).app d y) := e
    have h := v.property
    rw [e'] at h
    exact h
  obtain ⟨z,rfl⟩ := (c _ _ _).mpr h
  exact ⟨z,Subtype.ext e.symm,rfl⟩

end Simplicial
end RSTT.Triangulated
