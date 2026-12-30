import HornLifts.Preserving.Factor

/-! The vertical presentation has the same objects and every selected enriched map. -/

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

def vertical (B : SSet.{u}) : families B ⟶ category B :=
  restrict (enlarge B) (closed B)
    (fun P => presented (show Family B from P).cart) enlarged_range

theorem vertical_forget (B : SSet.{u}) : vertical B ≫ inclusion B = enlarge B := rfl

def forgetVertical (P : category B) : Family B :=
  ⟨(asSlice P.1).left.obj,(asSlice P.1).hom.hom,P.2.1⟩

theorem forgetVertical_obj (P : Family B) :
    forgetVertical (B := B) ((vertical B).obj P) = P := rfl

theorem obj_forgetVertical (P : category B) :
    (vertical B).obj (forgetVertical P) = P := by
  apply Subtype.ext
  change presentation P.2.1 = asSlice P.1
  have t (Y : MarkedSSetOver B) (z : Vertical (B := B) Y) : presentation z.1 = Y := by
    rcases Y with ⟨⟨Y,E,k⟩,⟨⟨⟩⟩,⟨f,g⟩⟩
    change Y ⟶ B at f
    have e : E = {e | IsCartesianEdge f e ∧ ∃ t : Δ[0] ⟶ B, e ≫ f = stdSimplex.σ 0 ≫ t} :=
      Set.ext z.2
    subst E
    rfl
  exact t _ P.2

theorem vertical_bijective (B : SSet.{u}) : Function.Bijective (vertical B).obj :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun P => forgetVertical (B := B) P,fun P => forgetVertical_obj (B := B) P,
      fun P => obj_forgetVertical (B := B) P⟩

instance vertical_isIso (B : SSet.{u}) : IsIso (vertical B) :=
  enriched_iso (vertical B) (vertical_bijective B)
    (restrict_map_iso (enlarge B) (closed B)
      (fun P => presented (show Family B from P).cart) enlarged_range)

end RSTT.Grothendieck.HornLifts.Diagrams
