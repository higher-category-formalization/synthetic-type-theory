import TriangulatedModel.FamilyNamed

/-!
# A lifting problem with a varying parameter

The type of the comparison test can be read at any substitution.
Pulling back its region preserves the presentation by a subobject.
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


namespace Simplicial.Family
open Universe.Split
variable {A D X B : Cubes.{u}} {p : X ⟶ B} {d : D ⟶ A} {k : D ⟶ X} {f : A ⟶ B}
    (s : IsPullback k d p f)


open MonoidalCategory

abbrev translate (f : A ⟶ B) : parametersOf A ⟶ parametersOf B := f ▷ squareBase

theorem project_first (f : A ⟶ B) :
    translate f ≫ base B = base A ≫ f :=
  CartesianMonoidalCategory.whiskerRight_fst _ _

theorem project_second (f : A ⟶ B) :
    translate f ≫ CartesianMonoidalCategory.snd B squareBase =
      CartesianMonoidalCategory.snd A squareBase :=
  CartesianMonoidalCategory.whiskerRight_snd _ _

variable {x y : Over (parametersOf A)} (j : x ⟶ y) [Mono j.left]

abbrev changed (f : A ⟶ B) (x : Over (parametersOf A)) :=
  Over.mk (x.hom ≫ translate f)

def arrow (f : A ⟶ B) {x y : Over (parametersOf A)} (j : x ⟶ y) :
    changed f x ⟶ changed f y :=
  Over.homMk j.left ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ translate f) (Over.w j)))

theorem transfer_ext (h : trivialFibrations _ (atComparison p f)) :
    Extends (regionOf B) (source p) (arrow f j) := by
  have : Mono (arrow f j).left := inferInstanceAs (Mono j.left)
  let t := pullback.lift (y.hom ≫ base A) (y.hom ≫ translate f)
    (show (y.hom ≫ base A) ≫ f = (y.hom ≫ translate f) ≫ base B by
      rw [Category.assoc,Category.assoc,project_first])
  exact (extends_iff _ _ _).mp h (arrow f j) t (pullback.lift_snd _ _ _).symm

theorem transfer_region (f : A ⟶ B) (y : Over (parametersOf A)) :
    ∃ l, IsPullback (first y (regionOf A)) l (changed f y).hom (regionOf B).hom := by
  let u := IsPullback.of_hasPullback (CartesianMonoidalCategory.snd A squareBase) regionMap
  let v := IsPullback.of_hasPullback (CartesianMonoidalCategory.snd B squareBase) regionMap
  have q := (IsPullback.of_hasPullback y.hom (regionOf A).hom).paste_vert u
  have e : (changed f y).hom ≫ CartesianMonoidalCategory.snd B squareBase =
      y.hom ≫ CartesianMonoidalCategory.snd A squareBase :=
    (Category.assoc _ _ _).trans (congrArg (y.hom ≫ ·) (project_second f))
  let l := v.lift (first y (regionOf A) ≫ (changed f y).hom)
    (second y (regionOf A) ≫ pullback.snd (CartesianMonoidalCategory.snd A squareBase) regionMap)
    (by rw [Category.assoc,e];exact q.w)
  refine ⟨l,IsPullback.of_bot ?_ (v.lift_fst _ _ _).symm v⟩
  rw [e,v.lift_snd]
  exact q

include s in
theorem transport (h : trivialFibrations _ (atComparison p f))
    (a : x.left ⟶ D) (b : pullback y.hom (regionOf A).hom ⟶ D)
    (ha : a ≫ d = x.hom ≫ base A) (hb : b ≫ d = first y (regionOf A) ≫ y.hom ≫ base A)
    (w : first x (regionOf A) ≫ a = changeBase j (regionOf A) ≫ b) :
    ∃ c : y.left ⟶ D, j.left ≫ c = a ∧ first y (regionOf A) ≫ c = b ∧
      c ≫ d = y.hom ≫ base A := by
  obtain ⟨l,pb⟩ := transfer_region f y
  have e (z : Over (parametersOf A)) :
      (changed f z).hom ≫ base B = (z.hom ≫ base A) ≫ f := by
    change (z.hom ≫ translate f) ≫ _ = _
    rw [Category.assoc,project_first,Category.assoc]
  obtain ⟨g,m,n,r⟩ := apply_ext (regionOf B) (arrow f j) p (base B)
    (transfer_ext j h) pb (change_square j (regionOf A)) (a ≫ k) (b ≫ k)
    (by rw [e,Category.assoc,s.w,← Category.assoc,ha])
    (by rw [e,Category.assoc,s.w,← Category.assoc,hb,Category.assoc])
    (by rw [← Category.assoc,w,Category.assoc])
  let c := s.lift g (y.hom ≫ base A) (r.trans (e y))
  have cg : c ≫ k = g := s.lift_fst _ _ _
  have cd : c ≫ d = y.hom ≫ base A := s.lift_snd _ _ _
  refine ⟨c,?_,?_,cd⟩
  · apply s.hom_ext
    · rw [Category.assoc,cg]
      exact m
    · rw [Category.assoc,cd,← Category.assoc,Over.w,ha]
  · apply s.hom_ext
    · rw [Category.assoc,cg,n]
    · rw [Category.assoc,cd,hb]

end Simplicial.Family
end RSTT.Triangulated
