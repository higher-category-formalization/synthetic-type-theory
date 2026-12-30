import TriangulatedModel.ThickExtension

/-! Glue the unique local extensions over all representable
contexts. The vertical parameter of the context at P is X(P). -/
open CategoryTheory Opposite Limits TinyInterval.Derived
open scoped Simplicial
namespace RSTT.IntervalSite
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {X Y Z : Spaces.{u}} {m : Y ⟶ X} [Mono m]

namespace Panel

theorem vary_eval (m : Y ⟶ X) (P : Object) :
    vary P (m.app (op P)) ≫ eval X P = eval Y P ≫ m := by
  ext A d x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (m.naturality x.1.down.op).symm d) x.2

def glue (h : CoversChains m) (l : Local Z) (g : Y ⟶ Z) : X ⟶ Z where
  app A := point _ _ ≫ (extend h l g (eval X A.unop)).app A
  naturality := by
    intro A B i
    have e := NatTrans.congr_app (natural_extension h l g i.unop) B
    have t := congrArg (point B.unop (X.obj A) ≫ ·) e.symm
    rw [Category.assoc,← (extend h l g (eval X A.unop)).naturality]
    exact t

theorem glue_restrict (h : CoversChains m) (l : Local Z) (g : Y ⟶ Z) :
    m ≫ glue h l g = g := by
  apply NatTrans.ext
  funext A
  have r := on_part h l g _ _ _ (vary_eval m A.unop)
  have e := congrArg (point A.unop (Y.obj A) ≫ ·) (NatTrans.congr_app r A)
  rw [NatTrans.comp_app,NatTrans.comp_app,← Category.assoc _ (eval Y _ |>.app _),
    point_eval,Category.id_comp] at e
  exact e

theorem glue_unique (h : CoversChains m) (l : Local Z) (f : X ⟶ Z) :
    glue h l (m ≫ f) = f := by
  apply NatTrans.ext
  funext A
  let a := eval X A.unop
  have r : extend h l (m ≫ f) a = a ≫ f := by
    apply (unique h l a).injective
    exact (restrict h l _ _).trans (by
      dsimp
      rw [← Category.assoc,← pullback.condition,Category.assoc])
  change point _ _ ≫ (extend h l (m ≫ f) a).app A = _
  rw [r,NatTrans.comp_app,← Category.assoc]
  exact (congrArg (· ≫ f.app A) (point_eval X A.unop)).trans (Category.id_comp _)

end Panel

theorem global_strict (h : CoversChains m) (l : Local Z) : Cover.Inverts m Z := by
  constructor
  · intro f g e
    exact (Panel.glue_unique h l f).symm.trans
      ((congrArg (Panel.glue h l) e).trans (Panel.glue_unique h l g))
  · exact fun g => ⟨_,Panel.glue_restrict h l g⟩

theorem strict_detection (m : Y ⟶ X) [Mono m] :
    IsIso (onChains.map m) ↔ ∀ Z : Spaces.{u}, Local Z → Cover.Inverts m Z :=
  ⟨fun _ _ l => global_strict (covers_of_iso m) l,fun h => stable m h⟩

end
end RSTT.IntervalSite
