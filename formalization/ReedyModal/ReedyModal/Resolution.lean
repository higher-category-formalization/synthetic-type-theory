import ReedyModal.Constant

/-!
A relative replacement factors a map in the slice of bisimplicial sets.
The unit is a levelwise weak equivalence and has the left lifting property
against every Reedy fibration. One makes the choice at a generic display.
-/
open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Transfer.Geometric Families.Covariant Inverse Transport
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

namespace Resolved
variable {B E X Y : Double.{u}} {p : Hom E B}
open OpenCodes.Geometry
open MorphismProperty

structure Introduction (p : Hom E B) where
  total : Double.{u}
  unit : Hom E total
  drop : Hom total B
  triangle : drop.comp unit = p
  mono : Mono (map unit)
  weak : Levelwise unit

structure Replacement (p : Hom E B) extends Introduction p where
  fib : Fib drop

theorem existsReplacement (p : Hom E B) : Nonempty (Replacement p) := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  let f := factorizationData (trivialCofibrations _) (fibrations _) (map p)
  refine ⟨⟨⟨dataOf f.Z, input f.i, extract f.p, ?_, ?_, ?_⟩,?_⟩⟩
  · apply Hom.ext; intro k l x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app f.fac
      (_root_.Opposite.op (SimplexCategory.mk k))) (_root_.Opposite.op (SimplexCategory.mk l))) x
  · have h := ((cofibrations _).arrow_mk_iso_iff (inputIso f.i)).mpr f.hi.1
    rw [c.cof] at h
    exact h
  · unfold Levelwise
    rw [← c.weak]
    exact ((weakEquivalences _).arrow_mk_iso_iff (inputIso f.i)).mpr f.hi.2
  · apply (c.fib _).mp
    rw [fibration_iff]
    exact ((fibrations _).arrow_mk_iso_iff (outputIso f.p)).mpr f.hp

theorem Replacement.induction (R : Replacement p) {q : Hom X Y} (hq : Fib q) :
    Lifts R.unit q := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  have : Cofibration (map R.unit) := by rw [cofibration_iff,c.cof]; exact R.mono
  have : WeakEquivalence (map R.unit) := by rw [weakEquivalence_iff,c.weak]; exact R.weak
  have := (c.fib _).mpr hq
  exact (lifting _ _).mpr inferInstance

abbrev Flat (X : Double.{u}) := Replacement (terminalMap (flat X))

def resolve (X : Double.{u}) : Flat X := Classical.choice (existsReplacement _)

theorem Flat.fibrant (R : Flat X) : Fib (terminalMap R.total) := by
  have e : R.drop = terminalMap R.total := Hom.ext fun _ => ULift.ext (Subsingleton.elim _ _)
  rw [← e]; exact R.fib

theorem Flat.counit (R : Flat X) (h : Fib (terminalMap X)) :
    ∃ f : Hom R.total X, f.comp R.unit = OpenCodes.Geometry.forget X := by
  obtain ⟨f,hf,_⟩ := R.induction h (OpenCodes.Geometry.forget X) (terminalMap R.total) rfl
  exact ⟨f,hf⟩

theorem Flat.negative (R : Flat X) {a : Hom E R.total} (ha : Fib a) : Backward a :=
  backward ha (lastEnd R.weak (Flat.fibrant R))

variable {D Γ Δ : Double.{u+1}}

theorem against (R : Flat D) (a : Codes.Code R.total) (g : Hom Γ R.total) :
    CodesPi.Against (a.comp g) :=
  CodesPi.pull (Flat.negative R (pull_fibration Codes.d a genericReedy)) g

def pi (R : Flat D) (a : Codes.Code R.total) (g : Hom Γ R.total)
    (b : CodesPi.Space (Codes.Extend (a.comp g))) : CodesPi.Space Γ :=
  CodesPi.pi (against R a g) b

theorem pi_el (R : Flat D) (a : Codes.Code R.total) (g : Hom Γ R.total)
    (b : CodesPi.Space (Codes.Extend (a.comp g))) :
    embed.comp (pi R a g b) = Codes.pi (a := a.comp g) (embed.comp b) :=
  CodesPi.pi_el (against R a g) b

theorem pi_pull (R : Flat D) (a : Codes.Code R.total) (g : Hom Γ R.total)
    (b : CodesPi.Space (Codes.Extend (a.comp g))) (i : Hom Δ Γ) :
    pi R a (g.comp i) (b.comp (lift Codes.d (a.comp g) i)) = (pi R a g b).comp i :=
  CodesPi.pi_pull (against R a g) b i

end Resolved
end
end RSTT.Simplicial.DirectedUniverse.Modal
