import TriangulatedModel.ThickCounter
import LeanFormalizations.CompleteSegalSpaces.YonedaEvaluation

/-! The tensor and interval powers on the enlarged cube site.
The same explicit transposes as in CubicalReflection.Power work
with the new product projections and graph maps. -/

open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial TinyInterval.Derived
namespace RSTT.IntervalSite
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev Spaces := Objectᵒᵖ ⥤ SSet.{u}

abbrev shift : Spaces.{u} ⥤ Spaces.{u} :=
  (Functor.whiskeringLeft _ _ _).obj extend.op

abbrev right : Spaces.{u} ⥤ Spaces.{u} := extend.op.ran

def tiny : shift.{u} ⊣ right := extend.op.ranAdjunction SSet.{u}

theorem tiny_quillen : HigherToposTheory.IsQuillenAdjunction tiny.{u} :=
  TinyInterval.Derived.change_quillen extend.op

def interval : Spaces.{u} where
  obj P := (Functor.const _).obj (ULift.{u} (P.unop ⟶ I))
  map i := { app := fun _ => ↾fun a => ⟨i.unop ≫ a.down⟩, naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

namespace Power
private theorem atPoint {A B : Type u} {f g : A ⟶ B} (h : f = g) (x : A) : f x = g x :=
  ConcreteCategory.congr_hom h x
variable {X Y : Spaces.{u}}

def curry (f : X ⊗ interval ⟶ Y) : X ⟶ shift.obj Y where
  app P :=
    { app := fun d => ↾fun x => (f.app (op (next P.unop))).app d
        ((X.map (drop _).op).app d x, ⟨axis _⟩)
      naturality := by
        intro d e i
        ext x
        exact (congrArg (fun z => (f.app (op (next P.unop))).app e (z, ⟨axis _⟩))
          (atPoint ((X.map (drop _).op).naturality i) x)).trans
            (atPoint ((f.app (op (next P.unop))).naturality i)
              ((X.map (drop P.unop).op).app d x, ULift.up.{u} (axis P.unop))) }
  naturality := by
    intro P Q i
    ext d x
    have h : i ≫ (drop Q.unop).op =
        (drop P.unop).op ≫ (extend.map i.unop).op := rfl
    have k := congrArg (fun a => (a.app d) x)
      ((X.map_comp i (drop _).op).symm.trans
        ((congrArg X.map h).trans (X.map_comp _ _)))
    exact (congrArg (fun z => (f.app (op (next Q.unop))).app d (z, ⟨axis _⟩)) k).trans
      (atPoint (NatTrans.congr_app (f.naturality (extend.map i.unop).op) d)
        ((X.map (drop _).op).app d x, ULift.up.{u} (axis P.unop)))

def uncurry (g : X ⟶ shift.obj Y) : X ⊗ interval ⟶ Y where
  app P :=
    { app := fun d => ↾fun x => (Y.map (graph x.2.down).op).app d ((g.app P).app d x.1)
      naturality := by
        intro d e i
        ext x
        exact (congrArg ((Y.map (graph x.2.down).op).app e)
          (atPoint ((g.app P).naturality i) x.1)).trans
            (atPoint ((Y.map (graph x.2.down).op).naturality i) _) }
  naturality := by
    intro P Q i
    ext d x
    have h : (extend.map i.unop).op ≫ (graph (i.unop ≫ x.2.down)).op =
        (graph x.2.down).op ≫ i := rfl
    have k := (Y.map_comp (extend.map i.unop).op
        (graph (i.unop ≫ x.2.down)).op).symm.trans
      ((congrArg Y.map h).trans (Y.map_comp _ _))
    exact (congrArg ((Y.map (graph (i.unop ≫ x.2.down)).op).app d)
      (atPoint (NatTrans.congr_app (g.naturality i) d) x.1)).trans
      (atPoint (NatTrans.congr_app k d) ((g.app P).app d x.1))

theorem uncurry_curry (f : X ⊗ interval ⟶ Y) : uncurry (curry f) = f := by
  ext P d x
  have h := (X.map_comp (drop _).op (graph x.2.down).op).symm.trans
    (X.map_id P)
  exact (atPoint (NatTrans.congr_app (f.naturality
    (graph x.2.down).op) d)
      ((X.map (drop _).op).app d x.1, ULift.up.{u} (axis P.unop))).symm.trans
    (congrArg (fun z => (f.app P).app d (z,x.2))
      (atPoint (NatTrans.congr_app h d) x.1))

theorem curry_uncurry (g : X ⟶ shift.obj Y) : curry (uncurry g) = g := by
  ext P d x
  have h := (Y.map_comp (extend.map (drop P.unop)).op
      (graph (axis P.unop)).op).symm.trans (Y.map_id (op (next P.unop)))
  exact (congrArg ((Y.map (graph (axis P.unop)).op).app d)
    (atPoint (NatTrans.congr_app (g.naturality (drop _).op) d) x)).trans
      (atPoint (NatTrans.congr_app h d) ((g.app P).app d x))

end Power

def cylinder : tensorRight interval.{u} ⊣ shift :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun _ _ => ⟨Power.curry,Power.uncurry,Power.uncurry_curry,Power.curry_uncurry⟩
    homEquiv_naturality_left_symm := fun _ _ => rfl
    homEquiv_naturality_right := fun _ _ => rfl }

end
end RSTT.IntervalSite
