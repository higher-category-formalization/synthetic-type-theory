import UniverseExtension.Decode
import UniverseExtension.ReedyEquivalence
import UniverseExtension.Trivial

/-! Equivalence extension with prescribed classifying maps. -/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.UniverseExtension
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {A B P Q : Double.{u}}

theorem weak_inverse {f : Hom P A} (hf : Weak f) (e : Double.Equiv P Q) :
    Weak (f.comp e.inv) := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  let b : obj Q ≅ obj P :=
    ⟨map e.inv,map e.hom,by ext i j z; exact e.right z,by ext i j z; exact e.left z⟩
  let k : CategoryTheory.Arrow.mk (map (f.comp e.inv)) ≅ CategoryTheory.Arrow.mk (map f) :=
    CategoryTheory.Arrow.isoMk b (CategoryTheory.Iso.refl _) (by ext i j z; rfl)
  unfold Weak at *
  rw [← c.weak] at *
  exact ((weakEquivalences _).arrow_mk_iso_iff k).mpr hf

namespace Decode

/-- A weak equivalence on the subobject extends with the prescribed
target code. Both the source code and the given map agree exactly
after restriction along the mono. -/
theorem extend_coded (i : Hom A B) [Mono (map i)] (im : Image i)
    (a : Hom A Codes.{u}) (b : Hom B Codes.{u})
    (g : Hom (Space a) (Sec.context (project b) i)) (hg : Weak g)
    (over : (Sec.drop (project b) i).comp g = project a) :
    ∃ (d : Hom B Codes.{u}) (hd : d.comp i = a) (t : Hom (Space d) (Space b)),
      Weak t ∧ (project b).comp t = project d ∧
        t.comp (along i hd) = (Sec.var (project b) i).map.comp g := by
  obtain ⟨Q,f,hq,w,F,he,ht⟩ := extend_weak i (project a) (project b) (test a) (test b) g hg over
  obtain ⟨d,hd,e,h,k⟩ := align i im hq F he
  refine ⟨d,hd,f.comp e.inv,weak_inverse w e,Hom.ext ?_,Hom.ext ?_⟩
  · intro m n x
    exact (Hom.at h (e.inv.app x)).symm.trans (congrArg (project d).app (e.right x))
  · intro m n x
    rw [← k,← ht]
    exact congrArg f.app (e.left (F.tag.app x))

def raiseImage {X Y : Double.{0}} {i : Hom X Y} (im : Image i) : Image (grow.{u} i) where
  find y := (im.find y.down).map (fun x => ⟨⟨x.val⟩,congrArg ULift.up x.property⟩)
  hit x := by
    change (im.find (i.app x.down)).map _ = _
    erw [im.hit]
    rfl

/-- Every generating boundary square of these codes and fiberwise weak
equivalences has a filler. -/
theorem extend_boundary (m n : ℕ)
    (a : Hom (raise.{u} (wall m n)) Codes.{u})
    (b : Hom (raise.{u} (rectangle m n)) Codes.{u})
    (g : Hom (Space a) (Sec.context (project b) (grow (boundaryMap m n)))) (hg : Weak g)
    (over : (Sec.drop (project b) (grow (boundaryMap m n))).comp g = project a) :
    ∃ (d : Hom (raise.{u} (rectangle m n)) Codes.{u}) (hd : d.comp (grow (boundaryMap m n)) = a)
      (t : Hom (Space d) (Space b)),
      Weak t ∧ (project b).comp t = project d ∧
        t.comp (along (grow (boundaryMap m n)) hd) =
          (Sec.var (project b) (grow (boundaryMap m n))).map.comp g := by
  have := mono_wall.{u} m n
  exact extend_coded _ (raiseImage (wallImage m n)) a b g hg over

end Decode
end
end RSTT.Simplicial.UniverseExtension
