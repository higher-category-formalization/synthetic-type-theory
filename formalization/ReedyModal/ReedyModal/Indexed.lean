import ReedyModal.Resolution

/-! Stability under arbitrary changes of parameters. The source display need
only be a fibration in each horizontal degree, as happens for flat. -/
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
open BisimplicialReedy
local instance resolutionKan : ModelCategory SSet.{u} := kanQuillenModelCategory

def Objectwise (p : Hom E B) : Prop := ∀ i, Fibration ((map p).app i)

theorem componentwise (hp : Fib p) : Objectwise p :=
  (projectiveFibrations_iff _).mp (injectiveFibrations_le_projectiveFibrations _ _ _
    ((injectiveFibrations_iff_boundaryMatching _).mpr hp))

theorem flat_fib (hp : Fib p) : Objectwise (flatMap p) :=
  fun _ => componentwise hp (_root_.Opposite.op ⦋0⦌)

theorem object_pull (hp : Objectwise p) (a : Hom X B) : Objectwise (Sec.drop p a) := by
  intro i
  let sq := ((CategoryTheory.evaluation _ _).obj i).map_isPullback (context p a)
  rw [fibration_iff]
  exact (fibrations SSet).of_isPullback sq ((fibration_iff _).mp (hp i))

theorem proper (a : Hom X B) (i : Hom Y X) (hp : Objectwise p) (hi : Levelwise i) :
    Levelwise (lift p a i) := by
  apply (diagramWeakEquivalences_iff _).mpr
  intro d
  exact (isRightProper_iff SSet).mp KanModelStructure.rightProper
    (((CategoryTheory.evaluation _ _).obj d).map_isPullback (cartesian p a i).flip)
    (object_pull hp a d) ((diagramWeakEquivalences_iff _).mp hi d)

namespace Introduction
variable (R : Introduction p)

def introAt (a : Hom X B) : Hom (Sec.context p a) (Sec.context R.drop a) :=
  Sec.extend (Sec.drop p a) ⟨R.unit.comp (Sec.var p a).map, by
    exact (congrArg (fun t => Hom.comp t (Sec.var p a).map) R.triangle).trans (Sec.var p a).lies⟩

theorem square (a : Hom X B) :
    IsPullback (map (Sec.var p a).map) (map (R.introAt a))
      (map R.unit) (map (Sec.var R.drop a).map) := by
  refine IsPullback.of_bot (v₂₁ := map (Sec.drop R.drop a)) (v₂₂ := map R.drop) ?_ rfl
    (context R.drop a)
  have e : map R.unit ≫ map R.drop = map p := congrArg map R.triangle
  rw [e]
  exact context p a

theorem pull_fib_weak {a : Hom X B} (ha : Fib a) : Levelwise (R.introAt a) := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  have hv : Fib (Sec.var R.drop a).map := by
    apply (c.fib _).mp
    rw [fibration_iff]
    exact (fibrations _).of_isPullback (context _ _).flip ((fibration_iff _).mp ((c.fib _).mpr ha))
  unfold Levelwise
  rw [← c.weak,← weakEquivalence_iff]
  have hw : WeakEquivalence (map R.unit) := by rw [weakEquivalence_iff,c.weak]; exact R.weak
  exact (isRightProper_iff _).mp c.proper (R.square a) ((c.fib _).mpr hv) hw

/-- Factor the change of parameters. Use Reedy right properness along the
fibration, then Kan right properness degreewise along both displays. -/
theorem universal (hp : Objectwise p) (hd : Objectwise R.drop) (a : Hom X B) : Levelwise (R.introAt a) := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  obtain ⟨S⟩ := existsReplacement a
  have l := proper S.drop S.unit hp S.weak
  have r := proper S.drop S.unit hd S.weak
  have k := R.pull_fib_weak S.fib
  suffices ∀ {Z : Double.{u}} (b : Hom Z B) (i : Hom X Z),
      Levelwise (lift p b i) → Levelwise (lift R.drop b i) → Levelwise (R.introAt b) →
      Levelwise (R.introAt (b.comp i)) by
    rw [← S.triangle]; exact this S.drop S.unit l r k
  intro Z b i hl hr hk
  unfold Levelwise at *
  rw [← c.weak] at hl hr hk ⊢
  have hw := (weakEquivalences _).comp_mem _ _ hl hk
  exact (weakEquivalences _).of_postcomp _ _ hr hw

theorem eliminate_lift (hp : Objectwise p) (hd : Objectwise R.drop) (a : Hom X B) {V : Double.{u}} {m : Hom Y V}
    (hm : Fib m) : Lifts (R.introAt a) m := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  have : Cofibration (map (R.introAt a)) := by
    rw [cofibration_iff,c.cof]
    exact (R.square a).flip.mono_fst_of_mono R.mono
  have : WeakEquivalence (map (R.introAt a)) := by
    rw [weakEquivalence_iff,c.weak]; exact R.universal hp hd a
  have : Fibration (map m) := (c.fib _).mpr hm
  exact (lifting _ _).mpr inferInstance

end Introduction
end Resolved
end
end RSTT.Simplicial.DirectedUniverse.Modal
