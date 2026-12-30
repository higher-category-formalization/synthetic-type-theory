import CubicalReflection.Injective
import LeanFormalizations.CompleteSegalSpaces.YonedaEvaluation

/-! Horizontal interval exponentiation, transposition and change of
vertical parameter in the injective model. -/

open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial
namespace TinyInterval.Derived
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false

def interval : Cubes.{u} where
  obj P := (Functor.const _).obj (ULift.{u} (P.unop ⟶ Shape.interval))
  map i := { app := fun _ => ↾fun a => ⟨i.unop ≫ a.down⟩, naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

namespace Power
private theorem atPoint {A B : Type u} {f g : A ⟶ B} (h : f = g) (x : A) : f x = g x :=
  ConcreteCategory.congr_hom h x
variable {X Y : Cubes.{u}}

def curry (f : X ⊗ interval ⟶ Y) : X ⟶ power.obj Y where
  app P :=
    { app := fun d => ↾fun x => (f.app (op P.unop.next)).app d
        ((X.map (Shape.drop _).op).app d x, ⟨Shape.axis _⟩)
      naturality := by
        intro d e i
        ext x
        exact (congrArg (fun z => (f.app (op P.unop.next)).app e (z, ⟨Shape.axis _⟩))
          (atPoint ((X.map (Shape.drop _).op).naturality i) x)).trans
            (atPoint ((f.app (op P.unop.next)).naturality i)
              ((X.map (Shape.drop P.unop).op).app d x, ULift.up.{u} (Shape.axis P.unop))) }
  naturality := by
    intro P Q i
    ext d x
    have h : i ≫ (Shape.drop Q.unop).op =
        (Shape.drop P.unop).op ≫ (Shape.extend.map i.unop).op := rfl
    have k := congrArg (fun a => (a.app d) x)
      ((X.map_comp i (Shape.drop _).op).symm.trans
        ((congrArg X.map h).trans (X.map_comp _ _)))
    exact (congrArg (fun z => (f.app (op Q.unop.next)).app d (z, ⟨Shape.axis _⟩)) k).trans
      (atPoint (NatTrans.congr_app (f.naturality (Shape.extend.map i.unop).op) d)
        ((X.map (Shape.drop _).op).app d x, ULift.up.{u} (Shape.axis P.unop)))

def uncurry (g : X ⟶ power.obj Y) : X ⊗ interval ⟶ Y where
  app P :=
    { app := fun d => ↾fun x => (Y.map (Shape.graph x.2.down).op).app d ((g.app P).app d x.1)
      naturality := by
        intro d e i
        ext x
        exact (congrArg ((Y.map (Shape.graph x.2.down).op).app e)
          (atPoint ((g.app P).naturality i) x.1)).trans
            (atPoint ((Y.map (Shape.graph x.2.down).op).naturality i) _) }
  naturality := by
    intro P Q i
    ext d x
    have h : (Shape.extend.map i.unop).op ≫ (Shape.graph (i.unop ≫ x.2.down)).op =
        (Shape.graph x.2.down).op ≫ i := rfl
    have k := (Y.map_comp (Shape.extend.map i.unop).op
        (Shape.graph (i.unop ≫ x.2.down)).op).symm.trans
      ((congrArg Y.map h).trans (Y.map_comp _ _))
    exact (congrArg ((Y.map (Shape.graph (i.unop ≫ x.2.down)).op).app d)
      (atPoint (NatTrans.congr_app (g.naturality i) d) x.1)).trans
      (atPoint (NatTrans.congr_app k d) ((g.app P).app d x.1))

theorem uncurry_curry (f : X ⊗ interval ⟶ Y) : uncurry (curry f) = f := by
  ext P d x
  have h := (X.map_comp (Shape.drop _).op (Shape.graph x.2.down).op).symm.trans
    (X.map_id P)
  exact (atPoint (NatTrans.congr_app (f.naturality
    (Shape.graph x.2.down).op) d)
      ((X.map (Shape.drop _).op).app d x.1, ULift.up.{u} (Shape.axis P.unop))).symm.trans
    (congrArg (fun z => (f.app P).app d (z,x.2))
      (atPoint (NatTrans.congr_app h d) x.1))

theorem curry_uncurry (g : X ⟶ power.obj Y) : curry (uncurry g) = g := by
  ext P d x
  have h := (Y.map_comp (Shape.extend.map (Shape.drop P.unop)).op
      (Shape.graph (Shape.axis P.unop)).op).symm.trans (Y.map_id (op P.unop.next))
  exact (congrArg ((Y.map (Shape.graph (Shape.axis P.unop)).op).app d)
    (atPoint (NatTrans.congr_app (g.naturality (Shape.drop _).op) d) x)).trans
      (atPoint (NatTrans.congr_app h d) ((g.app P).app d x))

end Power

def cylinder : tensorRight interval.{u} ⊣ power :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun _ _ => ⟨Power.curry,Power.uncurry,Power.uncurry_curry,Power.curry_uncurry⟩
    homEquiv_naturality_left_symm := fun _ _ => rfl
    homEquiv_naturality_right := fun _ _ => rfl }

end
end TinyInterval.Derived
