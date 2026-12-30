import TriangulatedModel.Foundations
import CubicalReflection.Site

/-!
# Points and the two modalities of cohesion

Evaluation at the zero-dimensional cube takes values in simplicial sets.
Both adjoints retain all vertical simplices. Codiscrete values use the
entire set of vertices of the input shape.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

abbrev star : Shape := Shape.cube 0

def collapse (P : Shape) : P ⟶ star :=
  show P.points →o Fin 1 from ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

theorem terminal_point {P : Shape} (f g : P ⟶ star) : f = g := by
  apply OrderHom.ext
  funext x
  exact Subsingleton.elim (α := Fin 1) _ _

abbrev point : Cubes.{u} ⥤ SSet.{u} := (evaluation _ _).obj (op star)
abbrev constant : SSet.{u} ⥤ Cubes.{u} := Functor.const _
abbrev discrete : Cubes.{u} ⥤ Cubes.{u} := point ⋙ constant

variable {X Y : Cubes.{u}} {K L : SSet.{u}}

def extendPoint (f : K ⟶ point.obj X) : constant.obj K ⟶ X where
  app P := f ≫ X.map (collapse P.unop).op
  naturality := by
    intro P Q i
    change 𝟙 K ≫ _ = _
    rw [Category.id_comp, Category.assoc, ← X.map_comp]
    rfl

def pointEquiv (K : SSet.{u}) (X : Cubes.{u}) :
    (constant.obj K ⟶ X) ≃ (K ⟶ point.obj X) where
  toFun f := f.app (op star)
  invFun := extendPoint
  left_inv f := by
    ext P : 2
    exact (f.naturality (collapse P.unop).op).symm.trans (Category.id_comp _)
  right_inv f := by
    change f ≫ X.map (collapse star).op = _
    rw [terminal_point (collapse star) (𝟙 _), op_id, X.map_id]
    exact Category.comp_id _

def constantPoint : constant.{u} ⊣ point :=
  Adjunction.mkOfHomEquiv
    { homEquiv := pointEquiv
      homEquiv_naturality_left_symm := by
        intro L K X f g
        ext P : 2
        exact Category.assoc _ _ _
      homEquiv_naturality_right := by intros; rfl }

abbrev counit : discrete.{u} ⟶ 𝟭 _ := constantPoint.counit

theorem counit_app (X : Cubes.{u}) (P : Shape) :
    (counit.app X).app (op P) = X.map (collapse P).op := Category.id_comp _

/-- No connected components or truncation occurs in this power. -/
def atVertices (K : SSet.{u}) (P : Shape) : SSet.{u} where
  obj d := (star ⟶ P) → K.obj d
  map i := ↾fun v a => K.map i (v a)
  map_id d := by
    ext v a
    exact ConcreteCategory.congr_hom (K.map_id d) _
  map_comp i j := by
    ext v a
    exact ConcreteCategory.congr_hom (K.map_comp i j) _

def indiscrete (K : SSet.{u}) : Cubes.{u} where
  obj P := atVertices K P.unop
  map i := { app := fun _ => ↾fun v a => v (a ≫ i.unop), naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

def codiscrete : SSet.{u} ⥤ Cubes.{u} where
  obj := indiscrete
  map f :=
    { app := fun _ =>
        { app := fun d => ↾fun v a => f.app d (v a)
          naturality := by
            intro d e i
            ext v
            funext a
            exact ConcreteCategory.congr_hom (f.naturality i) _ }
      naturality := by intros; rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev sharp : Cubes.{u} ⥤ Cubes.{u} := point ⋙ codiscrete

def recordVertices (f : point.obj X ⟶ K) : X ⟶ codiscrete.obj K where
  app P :=
    { app := fun d => ↾fun x a => f.app d ((X.map a.op).app d x)
      naturality := by
        intro d e i
        ext x
        funext a
        exact (congrArg (f.app e) (ConcreteCategory.congr_hom ((X.map a.op).naturality i) x)).trans
          (ConcreteCategory.congr_hom (f.naturality i) _) }
  naturality := by
    intro P Q i
    ext d x
    funext a
    exact congrArg (f.app d)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp i a.op).symm d) x)

def atPoint (f : X ⟶ codiscrete.obj K) : point.obj X ⟶ K where
  app d := ↾fun x => (f.app (op star)).app d x (𝟙 star)
  naturality := by
    intro d e i
    ext x
    exact congrFun (ConcreteCategory.congr_hom ((f.app (op star)).naturality i) x) (𝟙 star)

def vertexEquiv (X : Cubes.{u}) (K : SSet.{u}) :
    (point.obj X ⟶ K) ≃ (X ⟶ codiscrete.obj K) where
  toFun := recordVertices
  invFun := atPoint
  left_inv f := by
    ext d x
    exact congrArg (f.app d)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id _) d) x)
  right_inv f := by
    ext P d x
    funext a
    exact congrFun (ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality a.op) d) x) (𝟙 star)

def pointCodiscrete : point.{u} ⊣ codiscrete :=
  Adjunction.mkOfHomEquiv
    { homEquiv := vertexEquiv
      homEquiv_naturality_left_symm := by intros; rfl
      homEquiv_naturality_right := by intros; rfl }

abbrev unit : 𝟭 _ ⟶ sharp.{u} := pointCodiscrete.unit

def discreteSharp : discrete.{u} ⊣ sharp := pointCodiscrete.comp constantPoint

end RSTT.Triangulated
