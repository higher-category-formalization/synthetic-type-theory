module

public import HigherToposTheory.Chapter3.MarkedStraighteningEquivalenceCriterion
public import HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeComposition
import all HigherToposTheory.Chapter3.MarkedStraighteningEquivalenceCriterion
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeComposition
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeUnit
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeUnitNaturality
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalPullbackMate
import all HigherToposTheory.Chapter3.MarkedPointStraighteningQuillen

/-!
# The ambient projection of marked straightening under base change

The comparison over a point can be formed either directly or in two steps.
Pasting the actual comparison units identifies the parameter components of
the two tensor comparisons.
-/

public section

open CategoryTheory MonoidalCategory SSet HigherToposTheory
open scoped Simplicial
open HigherToposTheory.MarkedSSet HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

universe u

namespace RSTT.Grothendieck.Straightening.BaseChange

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000
set_option maxRecDepth 5000

variable {T S : SSet.{u}} (t : T ⟶ S)

private abbrev st (S : SSet.{u}) :=
  coherentMarkedStraighteningFunctor (S := S) (𝟙 _)

private abbrev push (t : T ⟶ S) := Over.map (sharp.map t)

private abbrev pt := (straighteningBasePoint : SSet.{u})

private noncomputable def pointMap (q : S ⟶ pt) (X : MarkedSSetOver S) :
    (coherentMarkedStraighteningFunctor straighteningPointIdentity).obj ((push q).obj X) ⟶
      (constDiagramFunctor (coherentRealization.obj pt)).obj X.left :=
  (coherentMarkedStraighteningFunctor straighteningPointIdentity).map
      (Over.homMk (𝟙 X.left) (isTerminalSharpPoint.hom_ext _ _) :
        (push q).obj X ⟶ MarkedSSet.overPointFunctor.obj X.left) ≫
    pointDiagramToConst _ X.left (markedPointStraighteningComparisonNat.app X.left)

private def point (q : S ⟶ pt) (j : coherentRealization.obj S ⟶ coherentRealization.obj pt)
    (X : MarkedSSetOver S) (x : coherentRealization.obj S) :
    (((st S).obj X).value x).obj ⟶ X.left.obj :=
  (component (markedBaseChangeUnit q j (𝟙 _) straighteningPointIdentity
    (toPointSimplicialFunctor_unique _ _) X) x).hom ≫
  (component (pointMap q X) (j.obj x)).hom


private theorem ccomp {B : SmallSimplicialCategory.{u}} {F G H : MarkedSimplicialPresheafDiagram B}
    (f : F ⟶ G) (g : G ⟶ H) (x : B) :
    (component (f ≫ g) x).hom = (component f x).hom ≫ (component g x).hom := by
  rw [component_hom, MarkedSimplicialPresheafDiagram.comp_hom_eq,
    SimplicialPresheafDiagram.component_comp, component_hom, component_hom]

private theorem crest {A B : SmallSimplicialCategory.{u}} (i : A ⟶ B)
    {F G : MarkedSimplicialPresheafDiagram B} (f : F ⟶ G) (x : A) :
    (component ((MarkedSimplicialPresheafDiagram.restrict i).map f) x).hom =
      (component f (i.obj x)).hom := by
  rw [component_hom, component_hom]
  exact SimplicialPresheafDiagram.restrict_component i f.hom x

private theorem point_eq (q : S ⟶ pt) (j : coherentRealization.obj S ⟶ coherentRealization.obj pt)
    (X : MarkedSSetOver S) (x : coherentRealization.obj S) :
    point q j X x = (component ((straighteningToAmbient (S := S) (𝟙 _)).app X) x).hom := by
  have : q = straighteningToPoint S := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  subst q
  have : j = toPointSimplicialFunctor (coherentRealization.obj S) := toPointSimplicialFunctor_unique _ _
  subst j
  let q := straighteningToPoint S
  let j := toPointSimplicialFunctor (coherentRealization.obj S)
  let v := (coherentMarkedStraighteningPullbackLeftIso q j (𝟙 _) straighteningPointIdentity
    (toPointSimplicialFunctor_unique _ _)).inv.app X
  have hv : straighteningToAmbientAdj (𝟙 _) X = v ≫ pointMap q X := by
    simp only [straighteningToAmbientAdj, straighteningToPointIso, v, pointMap,
      coherentMarkedStraighteningPullbackLeftIso, Iso.trans_hom, Iso.symm_hom,
      Iso.trans_inv, NatTrans.comp_app, eqToIso.inv, eqToIso.hom, Category.assoc]
    rfl
  have hcomp : SimplicialPresheafDiagram.component
      (restrictConstToConst (coherentRealization.obj S) X.left).hom x = 𝟙 X.left.obj := by
    dsimp only [restrictConstToConst, SimplicialPresheafDiagram.component]
    exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x
  change point q j X x = (component ((extendAdjunction j).homEquiv _ _
    (straighteningToAmbientAdj (𝟙 _) X) ≫ restrictConstToConst _ X.left) x).hom
  rw [hv, Adjunction.homEquiv_naturality_right, ccomp, ccomp, crest]
  change _ = _ ≫ SimplicialPresheafDiagram.component (restrictConstToConst _ X.left).hom x
  rw [hcomp]
  exact (Category.comp_id _).symm

private abbrev h (t : T ⟶ S) :
    coherentRealization.map t ≫ 𝟙 _ = 𝟙 _ ≫ coherentRealization.map t :=
  (Category.comp_id _).trans (Category.id_comp _).symm

private theorem ambient (X : MarkedSSetOver T) (x : coherentRealization.obj T) :
    (component (markedBaseChangeUnit t (coherentRealization.map t) (𝟙 _) (𝟙 _) (h t) X) x).hom ≫
      (component ((straighteningToAmbient (S := S) (𝟙 _)).app ((push t).obj X))
        ((coherentRealization.map t).obj x)).hom =
    (component ((straighteningToAmbient (S := T) (𝟙 _)).app X) x).hom := by
  let q := straighteningToPoint S
  let i := coherentRealization.map t
  let j := toPointSimplicialFunctor (coherentRealization.obj S)
  rw [← point_eq q j, ← point_eq (t ≫ q) (i ≫ j)]
  have he := originalBaseChangeComponent_comp t i (𝟙 _) (𝟙 _) (h t)
    q j straighteningPointIdentity (toPointSimplicialFunctor_unique _ _) X x
  have hi : (component (markedStraighteningPushforwardLegCompare t q straighteningPointIdentity X)
      (j.obj (i.obj x))).hom = 𝟙 _ := by
    change SimplicialPresheafDiagram.component (𝟙 _) _ = _
    exact SimplicialPresheafDiagram.component_id _ _
  rw [hi] at he
  unfold point
  refine (Category.assoc _ _ _).symm.trans ?_
  refine congrArg (· ≫ (component (pointMap q ((push t).obj X)) (j.obj (i.obj x))).hom) ?_
  exact (congrArg (_ ≫ ·) (Category.comp_id _)).symm.trans he
private abbrev unit (X : MarkedSSetOver T) :=
  markedBaseChangeUnit t (coherentRealization.map t) (𝟙 _) (𝟙 _) (h t) X

private theorem natural {X Y : MarkedSSetOver T} (f : X ⟶ Y) (x : coherentRealization.obj T) :
    (component (unit t X) x).hom ≫
      (component ((st S).map ((push t).map f)) ((coherentRealization.map t).obj x)).hom =
    (component ((st T).map f) x).hom ≫ (component (unit t Y) x).hom := by
  have e := congrArg (fun m => (component m x).hom)
    (markedBaseChangeUnit_natural t (coherentRealization.map t) (𝟙 _) (𝟙 _) (h t) f)
  dsimp only at e
  rw [ccomp, ccomp, crest] at e
  exact e.symm

open CartesianMonoidalCategory

private theorem cmp (X : MarkedSSetOver S) (K : SSet.{u}) (x : coherentRealization.obj S) :
    (component (markedSharpTensorComparison (𝟙 _) X K) x).hom =
      lift ((component ((straighteningToAmbient (𝟙 _)).app (sharpTensor K X)) x).hom ≫
        fst K X.left.obj) (component ((st S).map (sharpTensorSnd S K X)) x).hom := by
  unfold markedSharpTensorComparison
  rw [pairToSharpDiagramTensor_component, ccomp, constDiagramFunctor_map_component]
  rfl

private theorem tensor (X : MarkedSSetOver T) (K : SSet.{u}) (x : coherentRealization.obj T) :
    (component (unit t (sharpTensor K X)) x).hom ≫
      (component (markedSharpTensorComparison (𝟙 _) ((push t).obj X) K)
        ((coherentRealization.map t).obj x)).hom =
    (component (markedSharpTensorComparison (𝟙 _) X K) x).hom ≫
      (𝟙 K ⊗ₘ (component (unit t X) x).hom) := by
  rw [cmp, cmp]
  have h₁ := ambient t (sharpTensor K X) x
  have h₂ := natural t (sharpTensorSnd T K X) x
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ fst K X.left.obj) h₁)
  · simp only [Category.assoc, lift_snd, tensorHom_snd, lift_snd_assoc]
    exact h₂

end RSTT.Grothendieck.Straightening.BaseChange
