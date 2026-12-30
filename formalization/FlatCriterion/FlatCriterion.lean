import CoreComparison.Resolved
import RezkGeometry.Transfer

/-! The absolute flat counit for an arbitrary Reedy fibrant type.
The comparison is independent of the replacement and of the counit
extension. I-nullity tests the actual constant-line map. -/
open CategoryTheory Limits Opposite HomotopicalAlgebra
open HigherToposTheory LeanFormalizations.CompleteSegalSpaces
open RSTT.RezkComparison RSTT.RezkComparison.GroupoidAxes RSTT.YonedaBridge
open scoped Simplicial SSet.modelCategoryQuillen

namespace RSTT.FlatCriterion
open RSTT.Simplicial RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double RSTT.Simplicial.Transfer.Reedy
open RSTT.Simplicial.Split RSTT.Simplicial.Split.Parameter RSTT.Simplicial.Families
open RSTT.Simplicial.Families.Covariant
open DirectedUniverse.Modal DirectedUniverse.Modal.Resolved
open FlatComparison

universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

local instance kanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

variable {X : Double.{u}} (hx : Fib (terminalMap X)) (R : Flat X)
    {e : Double.Hom R.total X} (he : e.comp R.unit = OpenCodes.Geometry.forget X)

include hx in
/-- Convert the terminal-map convention used by the relative flat model. -/
theorem fibrant : IsReedyFibrant (obj X) :=
  (isReedyFibration_iff_isReedyFibrant_of_isTerminal terminalObj (map (terminalMap X))).mp hx

include he in
theorem comparison (w : Levelwise e) :
    Levelwise (OpenCodes.Geometry.forget X) := by
  rw [← he]
  intro d
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ (R.weak d) (w d)

include hx he in
theorem groupoidal_iff : Levelwise e ↔ GroupoidalCSS (obj X) := by
  constructor
  · intro w
    exact FlatComparison.groupoidal terminalObj (constLeft (comparison R he w) hx)
  · intro g d
    exact (GroupoidAxes.square ((map e).naturality (Axes.drop d))
      (level (ResolvedCore.space R) d) (level g d)).mp (ResolvedCore.objects R he)

include hx he in
theorem ends (w : Levelwise e) : Triv (atEnd X 0) ∧ Triv (atEnd X 1) :=
  ⟨startEnd (comparison R he w) hx,lastEnd (comparison R he w) hx⟩

/-- The comparison in (A.29) is a fibration already before the
covariance hypothesis. -/
theorem start_fibration {E B : Double.{u}} {p : Double.Hom E B} (hp : Fib p) :
    Fib (a29 p) := by
  have t := (hornTest _).mpr (shape_fibration Lower.inside p hp)
  exact (hornTest _).mp fun m n j =>
    (((Lower.comparison p).trans (Start.compare p)).lifts _).mp (t m n j)

def INull (X : Double.{u}) := Levelwise (still X)

include hx in
theorem of_null (d : INull X) : GroupoidalCSS (obj X) := by
  apply FlatComparison.groupoidal terminalObj (p := map (terminalMap X))
  apply (a29_test (terminalMap X) hx).mp
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  have : Fibration (map (a29 (terminalMap X))) := (c.fib _).mpr (start_fibration hx)
  unfold INull Levelwise at d
  rw [← c.weak,← weakEquivalence_iff] at d
  have : WeakEquivalence (map (still X)) := d
  have k : map (still X) ≫ map (atEnd X 0) = 𝟙 _ := congrArg map (still_end X 0)
  have : WeakEquivalence (map (atEnd X 0)) := weakEquivalence_of_precomp_of_fac k
  let t := (Sec.var (terminalMap X) (atEnd unitObject 0)).map
  have : WeakEquivalence (map t) :=
    ((mem_trivialFibrations_iff _).mp ((c.triv _).mpr (Resolved.projection X 0))).2
  have f : map (a29 (terminalMap X)) ≫ map t = map (atEnd X 0) := rfl
  have : WeakEquivalence (map (a29 (terminalMap X))) :=
    weakEquivalence_of_postcomp_of_fac f
  exact (c.triv _).mp (mem_trivialFibrations _)

include hx he in
theorem null_iff : Levelwise e ↔ INull X := by
  refine ⟨fun w => ?_,fun d => (groupoidal_iff hx R he).mpr (of_null hx d)⟩
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  have : WeakEquivalence (map (atEnd X 0)) :=
    ((mem_trivialFibrations_iff _).mp ((c.triv _).mpr (ends hx R he w).1)).2
  have k : map (still X) ≫ map (atEnd X 0) = 𝟙 _ := congrArg map (still_end X 0)
  have : WeakEquivalence (map (still X)) := weakEquivalence_of_postcomp_of_fac k
  unfold INull Levelwise
  rw [← c.weak,← weakEquivalence_iff]
  infer_instance

include hx he in
theorem discrete_iff : Levelwise e ↔
    Nonempty (Classified.interpretation (fibrant hx)
      (Segal.discreteForm Classified.baseForm)).Value :=
  (groupoidal_iff hx R he).trans ((Classified.transfer (fibrant hx)).symm.trans
    (Classified.discrete_iff (fibrant hx)).symm)

include hx he in
theorem canonical {R' : Flat X} {e' : Double.Hom R'.total X}
    (h' : e'.comp R'.unit = OpenCodes.Geometry.forget X) :
    Levelwise e ↔ Levelwise e' :=
  (groupoidal_iff hx R he).trans (groupoidal_iff hx R' h').symm

namespace Internal
variable {A B : Double.{u}} (ha : Fib (terminalMap A))
    (hb : Fib (terminalMap B)) (f : Double.Hom A B)

def carrier (ha : Fib (terminalMap A)) : TypeOver unitObject.{u} :=
  ⟨⟨_,_,terminalMap A,ha⟩,.id _⟩

def act : Field (carrier ha) (carrier hb) := ⟨f.comp (fresh (carrier ha)).map,rfl⟩

def unpack (A : Double.{u}) :
    obj (Sec.context (terminalMap A) (.id unitObject)) ≅ obj A where
  hom := map (Sec.var (terminalMap A) (.id _)).map
  inv := map (Sec.extend (p := terminalMap A) (a := .id _) (terminalMap A) ⟨.id _,rfl⟩)
  hom_inv_id := by
    ext m n z
    exact Subtype.ext (Prod.ext z.property rfl)
  inv_hom_id := rfl

theorem equivalent_iff :
    Nonempty (equivalent (carrier ha) (carrier hb) (act ha hb f)).Value ↔
      Levelwise f := by
  let D := carrier ha
  let C := carrier hb
  let F : Display admissible.{u} :=
    ⟨_,_,sum D.d.p (paths C.d).q,sum_fib ha (paths_valid C.d).endpoints⟩
  have h := Fibers.equiv_iff (p := D.d.p) (q := C.d.p) (a := D.name) (b := C.name)
    (act ha hb f) ha (paths_valid C.d) (paths_valid F)
  let e : CategoryTheory.Arrow.mk (map (Fibers.total (p := D.d.p) (a := D.name)
      (b := C.name) (act ha hb f))) ≅ CategoryTheory.Arrow.mk (map f) :=
    CategoryTheory.Arrow.isoMk (unpack A) (unpack B) (by rfl)
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  refine h.trans ?_
  unfold Levelwise
  rw [← c.weak]
  exact (weakEquivalences _).arrow_mk_iso_iff e

end Internal

include he in
theorem interpreted :
    Nonempty (equivalent (Internal.carrier (Flat.fibrant R))
      (Internal.carrier hx) (Internal.act (Flat.fibrant R) hx e)).Value ↔
    Nonempty (Classified.interpretation (fibrant hx)
      (Segal.discreteForm Classified.baseForm)).Value :=
  (Internal.equivalent_iff _ _ e).trans (discrete_iff hx R he)

end
end RSTT.FlatCriterion
