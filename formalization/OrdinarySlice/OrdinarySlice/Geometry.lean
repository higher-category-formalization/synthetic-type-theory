import OrdinarySlice.Evaluation

/-!
# Maps over the fixed-source arrow object

The comparison covers every strict map over the classifying base at the
level of natural transformations of bisimplicial sets. Its domain consists
of ordinary natural transformations from the representable.
-/
open CategoryTheory Opposite
open LeanFormalizations.CompleteSegalSpaces
open LeanFormalizations.CompleteSegalSpaces.YonedaArrowComparison
namespace RSTT.Simplicial.Split.Parameter.OrdinarySlice
open Transfer Double Geometric Families Families.Covariant
open ArrowColumns (Presentation)
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
open Transfer.Reedy (obj map diagram)

variable {X A E : Double.{u}}

def naturalMaps (A E : Double.{u}) : Hom A E ≃ (diagram A ⟶ diagram E) where
  toFun := Transfer.Reedy.nat
  invFun := Transfer.Reedy.raw
  left_inv _ := rfl
  right_inv _ := by ext d z; rfl

def maps (A E : Double.{u}) : Hom A E ≃ (obj A ⟶ obj E) :=
  let d : BisimplicialSet.{u} ≌ Transfer.Reedy.Diagram.{u} := Functor.currying
  (naturalMaps A E).trans d.symm.fullyFaithfulFunctor.homEquiv

theorem map_comp {A E X : Double.{u}} (p : Hom E X) (s : Hom A E) :
    map (p.comp s) = map s ≫ map p := by ext m n z; rfl

variable {a : Hom terminal X} {f : Hom A X} {i : Hom terminal A}
    (P : Presentation a f i)

abbrev Over (a : Hom terminal X) (p : Hom E X) :=
  {s : arrows (obj X) (ArrowColumns.vertex a) ⟶ obj E //
    s ≫ map p = target (obj X) (ArrowColumns.vertex a)}

def sectionsOver (p : Hom E X) : Sec p f ≃ Over a p :=
  let e : Sec p f ≃ {s : Hom A E // p.comp s = f} :=
    ⟨fun s => ⟨s.map,s.lies⟩,fun t => ⟨t.val,t.property⟩,fun _ => rfl,fun _ => rfl⟩
  let c : Hom A E ≃ (arrows (obj X) (ArrowColumns.vertex a) ⟶ obj E) :=
    (maps A E).trans (P.iso.homCongr (CategoryTheory.Iso.refl _))
  e.trans <| Equiv.subtypeEquiv c (by
    intro s
    change p.comp s = f ↔ (P.iso.inv ≫ map s ≫ 𝟙 _) ≫ map p = _
    rw [Category.comp_id,Category.assoc,← map_comp,CategoryTheory.Iso.inv_comp_eq,P.over_base]
    exact (maps A X).injective.eq_iff.symm)

theorem evaluated (p : Hom E X) (s : Sec p f) :
    constantArrowPoint (obj X) (ArrowColumns.vertex a) ≫ (sectionsOver P p s).val =
      ArrowColumns.point (value P s).map := by
  change _ ≫ (P.iso.inv ≫ map s.map ≫ 𝟙 _) = _
  rw [← P.identity,Category.comp_id,Category.assoc,P.iso.hom_inv_id_assoc]
  change (Restriction.terminalObject.from vertexObject ≫ map i) ≫ map s.map =
    Restriction.terminalObject.from vertexObject ≫ map (s.map.comp i)
  rw [Category.assoc,map_comp]

namespace Ordinary
open Transfer.NerveYoneda NerveYoneda.Family Families.LiftComparison.Representable

variable {C : Transfer.Cat.{u,u}} {d : C.Obj} {F : NerveYoneda.Family.{u,u,u} C}
    {f : Hom A C.object} {i : Hom terminal A}
    (S : Presentation (global (pointAt d)) f i)

def overEquiv : NatMap (represent d) F ≃ Over (global (pointAt d)) F.π :=
  (sections S).trans (sectionsOver S _)

theorem evaluation_at_identity (t : NatMap (represent d) F) :
    constantArrowPoint (obj C.object) (ArrowColumns.vertex (global (pointAt d))) ≫
      (overEquiv S t).val =
      ArrowColumns.point (atElement (F := F) terminal (NerveYoneda.Yoneda.evaluation t)).map := by
  have p := evaluated S F.π (sections S t)
  rw [evaluates] at p
  exact p

theorem every_map (s : Over (global (pointAt d)) F.π) :
    constantArrowPoint (obj C.object) (ArrowColumns.vertex (global (pointAt d))) ≫ s.val =
      ArrowColumns.point (atElement (F := F) terminal
        (NerveYoneda.Yoneda.evaluation ((overEquiv S).symm s))).map := by
  have p := evaluation_at_identity S ((overEquiv S).symm s)
  rw [Equiv.apply_symm_apply] at p
  exact p

end Ordinary
end
end RSTT.Simplicial.Split.Parameter.OrdinarySlice
