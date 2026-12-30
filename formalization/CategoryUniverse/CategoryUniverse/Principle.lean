import CategoryUniverse.OrdinaryProof
import CategoryUniverse.PathReading

/-! The classifying condition expressed as a vertical path over the
entire parameter object, with the code in the original small universe. -/
open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.CategoryUniverse
open Simplicial.Transfer Simplicial.Transfer.Double Simplicial.Transfer.Reedy
open Simplicial.Split Simplicial.Families Simplicial.DirectedUniverse.Modal.Resolved
open World World.Categories Simplicial.DirectedUniverse.Modal.OpenCodes.Geometry
open RSTT.RezkComparison RSTT.Simplicial.Split.Classified
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000
set_option maxRecDepth 5100
open Grothendieck Grothendieck.HornLifts Simplicial.UniverseExtension
open Simplicial.Families.Universe Simplicial.Split.Parameter
open Simplicial.DirectedUniverse.Inverse
namespace OrdinaryFamilies

variable {T : Double.{u+1}} (a : Hom T Codes.U.{u})

theorem read_classification {E B : Double.{u+1}} {p : Hom E B} (C : Classification p Codes.d)
    (k : Hom T B) (e : Deformation a (C.name.comp k)) :
    ∃ f : Sec p (k.comp (Sec.drop Codes.d a)),
      Levelwise (Fibers.total (p:=Codes.d) (a:=a) (b:=k) f) := by
  obtain ⟨g,hg⟩ := read_path e
  let f := C.decode (a:=k.comp (Sec.drop Codes.d a)) g
  refine ⟨f, (weak_size.{u+1,0}
    (VerticalUA.Classified.totalComparison (p:=Codes.d) (a:=a) (b:=k) C f)).mpr ?_⟩
  rw [show C.encode f = g from C.eta (a:=k.comp (Sec.drop Codes.d a)) g]
  exact hg

theorem path_iff (d : Hom T codes.{u}) :
    Nonempty (Deformation a (SmallCodes.forget.comp d)) ↔
      ∃ m : Field (domain a) (target d), Nonempty (equivalent (domain a) (target d) m).Value := by
  constructor
  · rintro ⟨p⟩
    obtain ⟨m,w⟩ := read_classification a (p:=Elements.project) SmallCodes.coding d p
    exact ⟨m,(internal_iff a d m).mpr w⟩
  · rintro ⟨m,e⟩
    exact classified_path a (p:=Elements.project) SmallCodes.coding d m ((internal_iff a d m).mp e)

variable (h : IsCompleteSegalSpaceSpec (Reedy.obj T))
    (t : IsCompleteSegalSpaceSpec (Reedy.obj (domain a).total))

theorem classified_iff :
    @admitted T a (inner a h t) ↔
      ∃ d : Hom T codes.{u}, Nonempty (Deformation a (SmallCodes.forget.comp d)) :=
  (classification a h t).trans (exists_congr fun d => (path_iff a d).symm)

include h t in
theorem comparison_iff (d : Hom T codes.{u}) :
    Nonempty (Deformation a (SmallCodes.forget.comp d)) ↔
      Nonempty (Straightening.Comparison (projection a) (Elements.code d)) := by
  rw [path_iff]
  constructor
  · rintro ⟨m,e⟩
    obtain ⟨p,v⟩ := reflects a d m h t e
    let c := Elements.classified d
    let f := rowMap a d m ≫ c.totalMap
    have w : f ≫ (familyOf (Elements.code d)).projection = projection a := by
      exact (Category.assoc _ _ _).trans ((congrArg (rowMap a d m ≫ ·) c.over).trans
        (row_over a d m))
    have r := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (reads a d m e h t)
    apply (presentation_iff p).mp
    refine ⟨⟨f,w,r.comp c.categorical,
      (preserves_iff p (familyOf (Elements.code d)).cocartesian w).mp ?_⟩⟩
    intro j hj
    rw [show f = rowMap a d m ≫ c.totalMap from rfl,← Category.assoc]
    exact c.cocartesian _ ((v _).mp hj)
  · rintro ⟨c⟩
    obtain ⟨m,w⟩ := transfer a d h t c
    exact ⟨m,w.internal⟩

include h t in
theorem unique (d d' : Hom T codes.{u}) (e : Deformation a (SmallCodes.forget.comp d)) :
    Nonempty (Deformation a (SmallCodes.forget.comp d')) ↔
      AreHomotopic (Elements.code d) (Elements.code d') := by
  obtain ⟨c⟩ := (comparison_iff a h t d).mp ⟨e⟩
  exact (comparison_iff a h t d').trans c.homotopic_iff.symm

end OrdinaryFamilies
end
end RSTT.CategoryUniverse
