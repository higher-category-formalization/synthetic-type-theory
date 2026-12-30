import TriangulatedModel.ThickPanels

/-! Unique extensions on a representable with vertical parameters
are automatically natural in changes of either parameter. -/

open CategoryTheory Opposite Limits TinyInterval.Derived
open scoped Simplicial
namespace RSTT.IntervalSite
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace Panel
variable {P Q : Object} {U V : SSet.{u}} {X Y Z : Spaces.{u}}

def eval (X : Spaces.{u}) (P : Object) : panel P (X.obj (op P)) ⟶ X where
  app A :=
    { app := fun d => ↾fun x => (X.map x.1.down.op).app d x.2
      naturality := by
        intro d e t
        ext x
        exact ConcreteCategory.congr_hom ((X.map x.1.down.op).naturality t) x.2 }
  naturality := by
    intro A B i
    ext d x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp x.1.down.op i) d) x.2

def point (P : Object) (V : SSet.{u}) : V ⟶ (panel P V).obj (op P) where
  app _ := ↾fun x => (ULift.up (𝟙 _),x)
  naturality := by intros; rfl

theorem point_eval (X : Spaces.{u}) (P : Object) :
    point _ _ ≫ (eval X P).app (op P) = 𝟙 _ := X.map_id (op P)

def change (i : Q ⟶ P) (V : SSet.{u}) : panel Q V ⟶ panel P V where
  app _ := { app := fun _ => ↾fun x => (ULift.up (x.1.down ≫ i),x.2), naturality := by intros; rfl }
  naturality := by intros; rfl

def vary (Q : Object) (k : U ⟶ V) : panel Q U ⟶ panel Q V where
  app _ :=
    { app := fun d => ↾fun x => (x.1,k.app d x.2)
      naturality := by
        intro d e i
        ext x
        refine Prod.ext rfl ?_
        exact ConcreteCategory.congr_hom (k.naturality i) (Prod.snd x) }
  naturality := by intros; rfl

theorem natural (X : Spaces.{u}) (i : Q ⟶ P) :
    change i _ ≫ eval X P = vary Q (X.map i.op) ≫ eval X Q := by
  ext A d x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp i.op x.1.down.op) d) x.2

variable {m : Y ⟶ X} [Mono m] (h : CoversChains m) (l : Local Z) (g : Y ⟶ Z)
include h l

theorem unique (a : panel P V ⟶ X) :
    Cover.Inverts (pullback.fst a m) Z :=
  panel_descent h a (𝟙 _) (by rw [Category.id_comp]; exact IsPullback.of_hasPullback _ _) (Cover.strict l)

noncomputable def extend (h : CoversChains m) (l : Local Z) (g : Y ⟶ Z) (a : panel P V ⟶ X) :
    panel P V ⟶ Z :=
  ((unique h l a).surjective (pullback.snd a m ≫ g)).choose

theorem restrict (a : panel P V ⟶ X) :
    pullback.fst a m ≫ extend h l g a = pullback.snd a m ≫ g :=
  ((unique h l a).surjective (pullback.snd a m ≫ g)).choose_spec

theorem on_part {W : Spaces.{u}} (a : panel P V ⟶ X) (b : W ⟶ panel P V) (c : W ⟶ Y)
    (e : b ≫ a = c ≫ m) :
    b ≫ extend h l g a = c ≫ g := by
  have w := congrArg (pullback.lift b c e ≫ ·) (restrict h l g a)
  rwa [pullback.lift_fst_assoc,pullback.lift_snd_assoc] at w

theorem commute {W : Spaces.{u}} (b : panel Q U ⟶ W) (a : W ⟶ X)
    (z : W ⟶ Z)
    (r : pullback.fst a m ≫ z = pullback.snd a m ≫ g) :
    b ≫ z = extend h l g (b ≫ a) := by
  apply (unique h l (b ≫ a)).injective
  let p := pullback.fst (b ≫ a) m
  let q := pullback.snd (b ≫ a) m
  have k : (p ≫ b) ≫ a = q ≫ m := (Category.assoc _ _ _).trans pullback.condition
  have w := congrArg (pullback.lift _ _ k ≫ ·) r
  rw [pullback.lift_fst_assoc,pullback.lift_snd_assoc,Category.assoc] at w
  exact w.trans (restrict h l g _).symm

theorem natural_extension (i : Q ⟶ P) :
    change i _ ≫ extend h l g (eval X P) =
      vary Q (X.map i.op) ≫ extend h l g (eval X Q) := by
  rw [commute h l g _ _ _ (restrict h l g (eval X P)),
    commute h l g _ _ _ (restrict h l g (eval X Q)),natural]

end Panel
end
end RSTT.IntervalSite
