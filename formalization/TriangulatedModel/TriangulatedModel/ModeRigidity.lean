import TriangulatedModel.ModeAction
import TriangulatedModel.Interval

/-!
# Rigidity of the cubical mode comparisons

The terminal cell detects maps of the indexing category. Naturality
against all representables therefore forces an endomorphism of the
identity, or of evaluation at the point, to be the identity. This
makes all diagrams of comparable normalized modes commute.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived Simplicial
open RSTT.LICS RSTT.LICS.Mode
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
attribute [local instance] kanQuillenModelCategory

namespace ModeAction
open Universe Opposite
attribute [local semireducible] SimplexCategory.Hom

private abbrev pt : Site := (Opposite.op star, Opposite.op ⦋0⦌)

private theorem detect {I : Site} {e : I ⟶ I} (h : ∀ a : I ⟶ pt, e ≫ a = a) :
    e = 𝟙 I := by
  apply Prod.ext
  · apply Quiver.Hom.unop_inj
    apply OrderHom.ext
    funext x
    let a : star ⟶ I.1.unop := show star.points →o I.1.unop.points from
      ⟨fun _ => x, fun _ _ _ => le_rfl⟩
    let b := SimplexCategory.const ⦋0⦌ I.2.unop 0
    exact congrArg (fun z : I ⟶ pt => (show star.points →o I.1.unop.points from
      z.1.unop) ((0 : Fin 1))) (h ⟨a.op,b.op⟩)
  · apply Quiver.Hom.unop_inj
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext x
    let a : star ⟶ I.1.unop := show star.points →o I.1.unop.points from
      ⟨fun _ => Interval.origin _, fun _ _ _ => le_rfl⟩
    let b := SimplexCategory.const ⦋0⦌ I.2.unop x
    exact congrArg (fun z : I ⟶ pt => z.2.unop.toOrderHom 0) (h ⟨a.op,b.op⟩)

private abbrev rep (I : Site) : Raw.{u} where
  obj J := ULift.{u} (I ⟶ J)
  map a := ↾fun z => ⟨z.down ≫ a⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private def realize {I : Site} {X : Cubes.{u}} (x : (raw.obj X).obj I) :
    diagram.obj (rep.{u} I) ⟶ X :=
  let f : rep I ⟶ raw.obj X :=
    { app _ := ↾fun z => (raw.obj X).map z.down x
      naturality := by
        intro J K a
        apply ConcreteCategory.hom_ext
        intro z
        exact ConcreteCategory.congr_hom ((raw.obj X).map_comp z.down a) x }
  diagram.map f ≫ uncurryEquiv.unitIso.inv.app X

private theorem at_id {I : Site} {X : Cubes.{u}} (x : (raw.obj X).obj I) :
    (raw.map (realize (X := X) x)).app I ⟨𝟙 I⟩ = x :=
  ConcreteCategory.congr_hom ((raw.obj X).map_id I) x

private abbrev Operation (I : Site) :=
  ∀ X : Cubes.{u}, (raw.obj X).obj I → (raw.obj X).obj I

private def Natural {I : Site} (f : Operation.{u} I) : Prop :=
  ∀ ⦃X Y : Cubes.{u}⦄ (g : X ⟶ Y) x, f Y ((raw.map g).app I x) = (raw.map g).app I (f X x)

private theorem fixed {I : Site} (f : Operation.{u} I) (n : Natural f)
    (h : f (diagram.obj (rep I)) ⟨𝟙 I⟩ = ⟨𝟙 I⟩) (X : Cubes.{u}) (x : (raw.obj X).obj I) :
    f X x = x := by
  have t := n (realize (X := X) x) ⟨𝟙 I⟩
  rw [h,at_id] at t
  exact t

private theorem zero (f : Operation.{u} pt) (n : Natural f) (X : Cubes.{u})
    (x : (raw.obj X).obj pt) : f X x = x := by
  apply fixed f n _ X x
  apply ULift.ext
  apply Prod.ext
  · apply Quiver.Hom.unop_inj
    exact terminal_point _ _
  · apply Quiver.Hom.unop_inj
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    exact Subsingleton.elim (α := Fin 1) _ _

private theorem determined {I : Site} (f : Operation.{u} I) (n : Natural f)
    (v : ∀ (X : Cubes.{u}) x (a : I ⟶ pt), (raw.obj X).map a (f X x) = (raw.obj X).map a x)
    (X : Cubes.{u}) (x : (raw.obj X).obj I) : f X x = x := by
  apply fixed f n _ X x
  apply ULift.ext
  apply detect
  intro a
  exact congrArg ULift.down (v (diagram.obj (rep I)) ⟨𝟙 I⟩ a)

private theorem central (α : 𝟭 Cubes.{u} ⟶ 𝟭 _) : α = 𝟙 _ := by
  let f : ∀ I : Site, Operation.{u} I := fun I X x => (raw.map (α.app X)).app I x
  have n : ∀ I, Natural (f I) := by
    intro I X Y g x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (fun t => raw.map t) (α.naturality g)) I) x
  apply NatTrans.ext
  funext X
  apply raw.map_injective
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  apply determined (f I) (n I) _ X x
  intro Y y a
  exact (ConcreteCategory.congr_hom ((raw.map (α.app Y)).naturality a) y).symm.trans
    (zero (f pt) (n pt) Y _)

private theorem center_point (α : point.{u} ⟶ point) : α = 𝟙 _ := by
  let f : ∀ d, Operation.{u} (Opposite.op star,d) := fun d X x => (α.app X).app d x
  have n : ∀ d, Natural (f d) := by
    intro d X Y g x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality g) d) x
  ext X d x
  apply determined (f d) (n d) _ X x
  intro Y y a
  obtain ⟨b,c⟩ := a
  have hb : b = 𝟙 _ := Quiver.Hom.unop_inj (terminal_point _ _)
  subst b
  change (point.obj Y).map c ((Y.map (𝟙 _)).app _ (f d Y y)) = (point.obj Y).map c ((Y.map (𝟙 _)).app _ y)
  rw [Y.map_id]
  exact (ConcreteCategory.congr_hom ((α.app Y).naturality c) y).symm.trans
    (zero _ (n _) Y _)

def points : ∀ μ : Mode, read.{u} μ ⋙ point ≅ point := fun μ => match μ with
  | .plain => Iso.refl _
  | .op => Iso.refl _
  | .flat => Iso.refl _
  | .sharp => Functor.isoWhiskerLeft point pointCodiscreteIso

private theorem agree {μ ν : Mode} (f g : read.{u} μ ⟶ read ν) :
    Functor.whiskerRight f point = Functor.whiskerRight g point := by
  apply (cancel_epi (points μ).inv).mp
  apply (cancel_mono (points ν).hom).mp
  exact (center_point _).trans (center_point _).symm

private theorem from_flat (ν : Mode) (f g : read.{u} .flat ⟶ read ν) : f = g := by
  apply NatTrans.ext
  funext X
  apply (pointEquiv (point.obj X) ((read ν).obj X)).injective
  exact NatTrans.congr_app (agree f g) X

private theorem to_sharp (μ : Mode) (f g : read.{u} μ ⟶ read .sharp) : f = g := by
  apply NatTrans.ext
  funext X
  apply (vertexEquiv ((read μ).obj X) (point.obj X)).symm.injective
  ext d x
  exact congrFun (ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app (agree f g) X) d) x) (𝟙 star)

private theorem op_unique (f g : opposite.{u} ⟶ opposite) : f = g := by
  have e : Functor.whiskerRight f opposite = Functor.whiskerRight g opposite := by
    apply (cancel_epi oppositeEquivalence.unitIso.hom).mp
    apply (cancel_mono oppositeEquivalence.unitIso.inv).mp
    exact (central _).trans (central _).symm
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext P
  exact NatTrans.congr_app (NatTrans.congr_app e X) P

theorem thin {μ ν : Mode} (h : Cell μ ν) (f g : read.{u} μ ⟶ read ν) : f = g := by
  rcases h with rfl | rfl | rfl
  · exact from_flat _ _ _
  · exact to_sharp _ _ _
  cases μ
  · exact (central f).trans (central g).symm
  · exact from_flat _ _ _
  · exact to_sharp _ _ _
  · exact op_unique f g

theorem lock_thin {μ ν : Mode} (h : Cell μ ν) (f g : lock.{u} ν ⟶ lock μ) : f = g :=
  (conjugateEquiv (adj μ) (adj ν)).injective (thin h _ _)

end ModeAction
end RSTT.Triangulated.Context
