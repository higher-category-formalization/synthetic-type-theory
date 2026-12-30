import TriangulatedModel.Functions

/-!
# Substitution across independently constructed binders

The displayed type in the new context may have been formed from
scratch. The projection and newest-variable equations then determine
the same substitution as the canonical comprehension map.
-/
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

def Over (a : A.Value) (a' : A'.Value) (f : Y ⟶ X) : Prop :=
  (Element.mk A'.d a'.val) = ⟨A.d,f ≫ a.val⟩

theorem over_mk {D : Display.{u}} {a : X ⟶ D.V} {b : Y ⟶ D.V}
    {t : (Family.mk D a).Value} {s : (Family.mk D b).Value}
    (h : s.val = f ≫ t.val) : Over t s f :=
  congrArg (Element.mk D) h

theorem Over.eq {D : Display.{u}} {a : X ⟶ D.V} {b : Y ⟶ D.V}
    {t : (Family.mk D a).Value} {s : (Family.mk D b).Value}
    (h : Over t s f) : s.val = f ≫ t.val :=
  eq_of_heq (Element.mk.inj h).2

theorem Over.same {a : A.Value} {b : (A.pull f).Value} (h : Over a b f) :
    b = substitute a f := Subtype.ext (eq_of_heq (Element.mk.inj h).2)

structure Along (A : Family X) (A' : Family Y) (f : Y ⟶ X)
    (k : A'.total ⟶ A.total) : Prop where
  type : A' = A.pull f
  base : k ≫ A.projection = A'.projection ≫ f
  term : A'.newest = A.newest.pull k

namespace Along
variable {k : A'.total ⟶ A.total} (h : Along A A' f k)

include h in
theorem canonical (e : A' = A.pull f) : k = model.lift A f A' e := by
  have w : k ≫ A.projection = A'.projection ≫ f := h.base
  have t : A'.newest = A.newest.pull k := h.term
  subst A'
  change k = A.lift f
  apply A.square.hom_ext
  · rw [Family.lift_coord]
    exact (eq_of_heq (Element.mk.inj t).2).symm
  · rw [w,Family.lift_projection]

variable {B : Family A.total} {B' : Family A'.total} (e : B' = B.pull k)
include h e

theorem pi : A'.pi B' = (A.pi B).pull f := by
  obtain ⟨p,w,t⟩ := h
  subst A'
  have z : k = A.lift f := canonical ⟨rfl,w,t⟩ rfl
  subst k
  subst B'
  exact A.pi_pull B f

theorem sigma : A'.sigma B' = (A.sigma B).pull f := by
  obtain ⟨p,w,t⟩ := h
  subst A'
  have z : k = A.lift f := canonical ⟨rfl,w,t⟩ rfl
  subst k
  subst B'
  exact A.sigma_pull B f

theorem body {g : (A.pi B).Value} {g' : (A'.pi B').Value} (r : Over g g' f) :
    Over (A.body B g) (A'.body B' g') k := by
  obtain ⟨p,w,t⟩ := h
  subst A'
  have z : k = A.lift f := canonical ⟨rfl,w,t⟩ rfl
  subst k
  subst B'
  have u : g' = A.change B g f := Subtype.ext (eq_of_heq (Element.mk.inj r).2)
  subst g'
  rw [Family.body_change]
  rfl

theorem lam {b : B.Value} {b' : B'.Value} (r : Over b b' k) :
    Over (A.lam B b) (A'.lam B' b') f := by
  obtain ⟨p,w,t⟩ := h
  subst A'
  have z : k = A.lift f := canonical ⟨rfl,w,t⟩ rfl
  subst k
  subst B'
  rw [r.same,Family.lam_pull]
  rfl

end Along
end Binder
end RSTT.Triangulated.Context
