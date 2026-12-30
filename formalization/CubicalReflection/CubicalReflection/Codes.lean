import CubicalReflection.Boundary

/-! Classifying tested names by a subpresheaf in the same universe.
The predicate is an image of all passing families. It takes values in
Prop even when the witnesses of the display are not unique. -/

open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped Simplicial
namespace TinyInterval.Derived.Test
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
private theorem atPoint {A B : Type u} {f g : A ⟶ B} (h : f = g) (x : A) : f x = g x :=
  ConcreteCategory.congr_hom h x

variable {E B X : Cubes.{u}} (p : E ⟶ B)

/-- The existential quantifies over small-valued presheaves in the
metatheory. No resizing or strict uniqueness of sections is required. -/
def Visible {P : Shapeᵒᵖ} {d : SimplexCategoryᵒᵖ} (y : (B.obj P).obj d) : Prop :=
  ∃ (X : Cubes.{u}) (b : X ⟶ B) (x : (X.obj P).obj d),
    Good p b ∧ (b.app P).app d x = y

def codes : Cubes.{u} where
  obj P :=
    { obj d := {y : (B.obj P).obj d // Visible p y}
      map {d e} i := ↾fun y => ⟨(B.obj P).map i y.val, by
        obtain ⟨X,b,x,h,r⟩ := y.property
        exact ⟨X,b,(X.obj P).map i x,h,(atPoint
          ((b.app P).naturality i) x).trans (congrArg ((B.obj P).map i) r)⟩⟩
      map_id d := by
        apply ConcreteCategory.hom_ext
        intro y
        exact Subtype.ext (atPoint ((B.obj P).map_id d) y.val)
      map_comp i j := by
        apply ConcreteCategory.hom_ext
        intro y
        exact Subtype.ext (atPoint ((B.obj P).map_comp i j) y.val) }
  map {P Q} f :=
    { app d := ↾fun y => ⟨(B.map f).app d y.val, by
        obtain ⟨X,b,x,h,r⟩ := y.property
        exact ⟨X,b,(X.map f).app d x,h,(atPoint
          (NatTrans.congr_app (b.naturality f) d) x).trans (congrArg ((B.map f).app d) r)⟩⟩
      naturality d e i := by
        apply ConcreteCategory.hom_ext
        intro y
        exact Subtype.ext (atPoint ((B.map f).naturality i) y.val) }
  map_id P := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro y
    exact Subtype.ext (atPoint (NatTrans.congr_app (B.map_id P) d) y.val)
  map_comp f g := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro y
    exact Subtype.ext (atPoint (NatTrans.congr_app (B.map_comp f g) d) y.val)

def forget : codes p ⟶ B where
  app _ := { app := fun _ => ↾Subtype.val, naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

instance : Mono (forget p) := by
  rw [NatTrans.mono_iff_mono_app]
  intro P
  rw [NatTrans.mono_iff_mono_app]
  intro d
  exact (mono_iff_injective _).mpr Subtype.val_injective

def name {b : X ⟶ B} (h : Good p b) : X ⟶ codes p where
  app P := {
    app d := ↾fun x => ⟨(b.app P).app d x, X,b,x,h,rfl⟩
    naturality d e i := by
      apply ConcreteCategory.hom_ext
      intro x
      exact Subtype.ext (atPoint ((b.app P).naturality i) x) }
  naturality P Q f := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (atPoint (NatTrans.congr_app (b.naturality f) d) x)

theorem good (b : X ⟶ codes p) : Good p (b ≫ forget p) := by
  intro P n x
  let v := SSet.yonedaEquiv (x ≫ b.app P)
  obtain ⟨Y,y,z,h,e⟩ := v.property
  have k : SSet.yonedaEquiv.symm z ≫ y.app P = x ≫ (b ≫ forget p).app P := by
    rw [SSet.yonedaEquiv_symm_comp,e]
    change SSet.yonedaEquiv.symm (((forget p).app P).app _ v) = _
    rw [← SSet.yonedaEquiv_symm_comp]
    unfold v
    rw [Equiv.symm_apply_apply, Category.assoc]
    rfl
  rw [← k]
  exact h P n _

theorem classification (b : X ⟶ B) :
    (∃ c : X ⟶ codes p, c ≫ forget p = b) ↔ OnCubes p b := by
  rw [cubes]
  exact ⟨by rintro ⟨c,rfl⟩; exact good p c, fun h => ⟨name p h,rfl⟩⟩

theorem generic [Fibration p] : trivialFibrations _ (pullback.snd p (forget p)) :=
  (good_iff _ _).mp (by simpa using good p (𝟙 _))

end
end TinyInterval.Derived.Test
