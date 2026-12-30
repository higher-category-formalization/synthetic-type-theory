import UniverseExtension.Equivalence
import UniverseExtension.Reedy

/-! Equivalence extension for Reedy fibrations in the level of the fibers. -/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite
open HigherToposTheory LeanFormalizations.CompleteSegalSpaces
open scoped SSet.modelCategoryQuillen Simplicial
namespace RSTT.Simplicial.UniverseExtension
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
local instance model : ModelCategory SSet.{u} := kanQuillenModelCategory
variable {A B P V : Double.{u}}

/-- Kan–Quillen weak equivalence at each horizontal degree. -/
def Weak (p : Hom P A) : Prop :=
  diagramWeakEquivalences SimplexCategoryᵒᵖ SSet.{u} (map p)

/-- A weak equivalence to the restriction of a Reedy fibration q
extends together with its domain over every mono. The new display is
a fibration. A pullback comparison preserves the given equivalence. -/
theorem extend_weak (i : Hom A B) [Mono (map i)] (p : Hom P A) (q : Hom V B)
    (hp : HornTest p) (hq : HornTest q) (g : Hom P (Sec.context q i))
    (hg : Weak g) (over : (Sec.drop q i).comp g = p) :
    ∃ (Q : Double.{u}) (f : Hom Q V), HornTest (q.comp f) ∧ Weak f ∧
      ∃ F : Classification p (q.comp f), F.name = i ∧
        f.comp F.tag = (Sec.var q i).map.comp g := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  have := (c.fib _).mpr ((hornTest _).mp hp)
  have := (c.fib _).mpr ((hornTest _).mp hq)
  have : WeakEquivalence (map g) := by
    rw [weakEquivalence_iff,c.weak]
    exact hg
  obtain ⟨Q,k,f,hk,sq,h,w⟩ := equivalence_extension c.cof
    (fun _ _ m _ => bisimplicialSlicePullback_isLeftAdjoint m) (map i) (map p) (map q)
    (map (Sec.drop q i)) (map (Sec.var q i).map) (context q i).flip (map g) (congrArg map over)
  refine ⟨dataOf Q,extract f,(hornTest _).mpr ((c.fib _).mp ?_),?_,
    ⟨classify_square i p (f ≫ map q) k sq,rfl,Hom.ext ?_⟩⟩
  · exact (fibration_iff _).mpr (((fibrations _).arrow_mk_iso_iff (extractIso (f ≫ map q))).mpr
      ((fibration_iff _).mp h))
  · unfold Weak
    rw [← c.weak]
    exact ((weakEquivalences _).arrow_mk_iso_iff (extractIso f)).mpr
      ((weakEquivalence_iff _).mp w)
  · intro m n x
    exact congrArg (fun a : obj P ⟶ obj V => (a.app (op ⦋m⦌)).app (op ⦋n⦌) x) hk

/-- Extend a trivial Reedy fibration along any mono. -/
theorem extend_rectangle (i : Hom A B) [Mono (map i)] (p : Hom P A) (hp : RectangleTest p) :
    ∃ (Q : Double.{u}) (q : Hom Q B), RectangleTest q ∧
      ∃ F : Classification p q, F.name = i := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  obtain ⟨_,_⟩ := (mem_trivialFibrations_iff _).mp ((c.triv _).mpr ((rectangleTest _).mp hp))
  obtain ⟨Q,q,k,sq,hq,wq⟩ := extend_trivial c.cof
    (fun _ _ m _ => bisimplicialSlicePullback_isLeftAdjoint m) (map i) (map p)
  exact ⟨dataOf Q,extract q,(rectangleTest _).mpr ((c.triv _).mp
    (((trivialFibrations _).arrow_mk_iso_iff (extractIso q)).mpr
      ((mem_trivialFibrations_iff _).mpr ⟨hq,wq⟩))),classify_square i p q k sq,rfl⟩

end
end RSTT.Simplicial.UniverseExtension
