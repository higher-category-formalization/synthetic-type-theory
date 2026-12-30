import TriangulatedModel.TripleChange
import TriangulatedModel.SectionStart
import TriangulatedModel.SplitStability

/-! # Substitution maps for packing and evaluating at a chosen point -/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory


namespace Binder
variable {X Y : Cubes.{u}} {A : Family X} {A' : Family Y} {f : Y ⟶ X}
    {k : A'.total ⟶ A.total} (h : Along A A' f k)

theorem identity {a b : A.Value} {a' b' : A'.Value}
    (e : A' = A.pull f) (ha : Over a a' f) (hb : Over b b' f) :
    A'.identity a' b' = (A.identity a b).pull f := by
  subst A'
  rw [ha.same,hb.same,Family.identity_pull]

namespace Along
include h

theorem unique {l : A'.total ⟶ A.total} (h' : Along A A' f l) : k = l :=
  (h.canonical h.type).trans (h'.canonical h.type).symm

theorem graph {a : A.Value} {a' : A'.Value} (r : Over a a' f) :
    A'.graph a' ≫ k = f ≫ A.graph a := by
  obtain ⟨p,w,t⟩ := h
  subst A'
  have z : k = A.lift f := canonical ⟨rfl,w,t⟩ rfl
  subst k
  rw [r.same,Family.graph_lift]

variable {B : Family A.total} {B' : Family A'.total} (e : B' = B.pull k)

theorem evaluate {a : A.Value} {a' : A'.Value} (e : B' = B.pull k) (r : Over a a' f) :
    (Element.mk B'.d (A'.evaluateAt B' a')) =
      ⟨B.d,Binder.lift (h.pi e) ≫ A.evaluateAt B a⟩ := by
  obtain ⟨p,w,t⟩ := h
  subst A'
  have z : k = A.lift f := canonical ⟨rfl,w,t⟩ rfl
  subst k
  subst B'
  let g := Binder.lift (A.pi_pull B f)
  have h₁ := (lifted (A.pi_pull B f)).base
  have h₂ : ((A.pull f).pi (B.pull (A.lift f))).coord = g ≫ (A.pi B).coord :=
    eq_of_heq (Element.mk.inj (lifted (A.pi_pull B f)).term).2
  have plug : (A.pull f).plugAt (B.pull (A.lift f)) a' = g ≫ A.plugAt B a := by
    apply pullback.hom_ext
    · erw [Family.plugAt_fst,Category.assoc,Family.plugAt_fst]; exact h₂
    · erw [Family.plugAt_snd,Category.assoc,Family.plugAt_snd,
        Family.input_pull,r.same,← Category.assoc _ (A.lift f),Family.graph_lift,Category.assoc]
      dsimp only [g]
      rw [← Category.assoc _ (A.pi B).projection,h₁,Category.assoc]
  apply congrArg (Element.mk B.d)
  rw [Family.evaluateAt,plug,Category.assoc]
  rfl

theorem packMap {l : B'.total ⟶ B.total}
    {m : (A'.sigma B').total ⟶ (A.sigma B).total}
    (r : Along B B' k l) (s : Along (A.sigma B) (A'.sigma B') f m) :
    A'.packMap B' ≫ m = l ≫ A.packMap B := by
  obtain ⟨p,w,t⟩ := h
  subst A'
  have z : k = A.lift f := canonical ⟨rfl,w,t⟩ rfl
  subst k
  obtain ⟨p',w',t'⟩ := r
  subst B'
  have z' : l = B.lift (A.lift f) := canonical ⟨rfl,w',t'⟩ rfl
  have z'' : m = A.sumLift B f :=
    s.unique ⟨A.sigma_pull B f,A.sumLift_proj B f,
      congrArg (Element.mk (A.sigma B).d) (A.sumLift_coord B f).symm⟩
  rw [z',z'']
  exact A.packMap_lift B f

end Along
end Binder
end RSTT.Triangulated.Context
