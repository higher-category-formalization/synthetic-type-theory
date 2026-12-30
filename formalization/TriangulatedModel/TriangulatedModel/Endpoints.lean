import TriangulatedModel.Reflexivity

/-!
# The two endpoints of a vertical path

The vertical interval is the standard one-simplex. Its endpoints are
included from a constant two-element set. This weight is distinct
from the represented horizontal, directed interval.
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

open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
abbrev ends : SSet.{u} := Interval.boolSet
abbrev pathWeight : SSet.{u} := Δ[1]

def endInclusion : ends.{u} ⟶ pathWeight.{u} where
  app d := ↾fun x => SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.const d.unop ⦋1⦌ (if x.down then 1 else 0))
  naturality := by intros; rfl

instance : Mono endInclusion.{u} := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  intro x y h
  have e := congrArg (fun z : pathWeight.{u}.obj d => (SSet.stdSimplex.objEquiv z).toOrderHom 0) h
  rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩
  · rfl
  · exact False.elim ((by decide : (0 : Fin 2) ≠ 1) e)
  · exact False.elim ((by decide : (1 : Fin 2) ≠ 0) e)
  · rfl

def chooseEnd (b : Bool) : 𝟙_ SSet.{u} ⟶ ends.{u} where
  app _ := ↾fun _ => ⟨b⟩
  naturality := by intros; rfl

variable {X E B : Cubes.{u}}

def byCases (f g : X ⟶ E) : constant.obj ends ⊗ X ⟶ E where
  app P :=
    { app := fun d => ↾fun x =>
        if x.1.down then (g.app P).app d x.2 else (f.app P).app d x.2
      naturality := by
        intro d e i
        ext x
        rcases x with ⟨⟨_ | _⟩,x⟩
        · exact ConcreteCategory.congr_hom ((f.app P).naturality i) x
        · exact ConcreteCategory.congr_hom ((g.app P).naturality i) x }
  naturality := by
    intro P Q i
    ext d x
    rcases x with ⟨⟨_ | _⟩,x⟩
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality i) d) x
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (g.naturality i) d) x

def endpoints (f g : X ⟶ E) : X ⟶ (exp ends).obj E := curry (byCases f g)

theorem endpoints_pre (f g : X ⟶ E) (b : Bool) :
    endpoints f g ≫ (pre (constant.map (chooseEnd b))).app E =
      (if b then g else f) ≫ still (𝟙_ SSet.{u}) E := by
  unfold endpoints still
  rw [curry_pre_app, ← curry_natural_left, whiskerLeft_snd]
  cases b <;> rfl

private theorem byCases_ext {f g : constant.obj ends ⊗ X ⟶ E}
    (h : ∀ b, constant.map (chooseEnd b) ▷ X ≫ f =
      constant.map (chooseEnd b) ▷ X ≫ g) : f = g := by
  ext P d x
  rcases x with ⟨⟨b⟩, x⟩
  let y : ((constant.obj (𝟙_ SSet.{u}) ⊗ X).obj P).obj d := (PUnit.unit, x)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (h b) P) d) y

theorem endpoints_ext {f g : X ⟶ (exp ends).obj E}
    (h : ∀ b, f ≫ (pre (constant.map (chooseEnd b))).app E =
      g ≫ (pre (constant.map (chooseEnd b))).app E) : f = g := by
  apply uncurry_injective
  apply byCases_ext
  intro b
  rw [← uncurry_pre_app, ← uncurry_pre_app, h b]

theorem endpoints_post (f g : X ⟶ E) (p : E ⟶ B) :
    endpoints f g ≫ (exp ends).map p = endpoints (f ≫ p) (g ≫ p) := by
  unfold endpoints exp
  rw [← curry_natural_right]
  apply congrArg curry
  ext P d x
  rcases x with ⟨⟨_ | _⟩,x⟩ <;> rfl

theorem endpoints_same (f : X ⟶ E) : endpoints f f = f ≫ still ends E := by
  apply endpoints_ext
  intro b
  rw [endpoints_pre, Category.assoc, still_pre, ite_self]

theorem endpoints_modal {M : Cubes.{u} ⥤ Cubes.{u}} {C : Cotensors M} (h : Normal C)
    (f g : X ⟶ E) :
    M.map (endpoints f g) ≫ (C.iso ends).hom.app E = endpoints (M.map f) (M.map g) := by
  apply endpoints_ext
  intro b
  rw [Category.assoc, ← C.comparison, ← Category.assoc, ← M.map_comp,
    endpoints_pre, endpoints_pre, M.map_comp, Category.assoc, h]
  cases b <;> rfl

end RSTT.Triangulated
