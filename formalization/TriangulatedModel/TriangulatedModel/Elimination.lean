import TriangulatedModel.Pairs

/-!
# One universal lifting problem for dependent elimination

An acyclic mono between two fibrations over the same parameter space
is stable under change of parameter. A first dependent product names a
motive on the target. A second one names a branch over the source.
The universal square is solved once for each pair of displays.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
open Universe.Split
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
attribute [local instance] kanQuillenModelCategory

structure Rule (D : Display.{u}) where
  E : Cubes.{u}
  p : E ⟶ D.V
  fib : Fibration p
  i : E ⟶ D.E
  over : i ≫ D.p = p
  acyclic : trivialCofibrations _ i

attribute [instance] Rule.fib

namespace Rule
variable {D : Display.{u}} (R : Rule D) {Γ Δ : Cubes.{u}} (x : Γ ⟶ D.V)

def arrow : Over.mk R.p ⟶ Over.mk D.p := Over.homMk R.i R.over

abbrev atName := ((act R.arrow).app (Over.mk x)).left

@[reassoc] theorem atName_fst :
    R.atName x ≫ pullback.fst x D.p = pullback.fst x R.p := act_first _ _

@[reassoc] theorem atName_snd :
    R.atName x ≫ pullback.snd x D.p = pullback.snd x R.p ≫ R.i := act_second _ _

theorem atName_trivial : trivialCofibrations _ (R.atName x) := by
  obtain ⟨c,w⟩ := (mem_trivialCofibrations_iff _).mp R.acyclic
  have : Mono R.arrow.left := (cof_iff _).mp c
  have : WeakEquivalence R.arrow.left := w
  exact trivial _ _ (fun j => Rows.component _ R.fib j) (fun j => Rows.component _ D.fib j)

variable (M : Display.{u})

abbrev source := pullback.fst (D.base M) R.p
abbrev test := R.atName (D.base M) ≫ D.read M
abbrev branch := pullback.fst (R.test M) M.p
abbrev branchValue := pullback.snd (R.test M) M.p
abbrev parameters := Products.object (R.source M) (R.branch M)
abbrev parameter := Products.display (R.source M) (R.branch M)

def inclusion : Over.mk (R.source M) ⟶ Over.mk (D.input M) :=
  Over.homMk (R.atName (D.base M)) (R.atName_fst _)

abbrev enter := ((act (R.inclusion M)).app (Over.mk (R.parameter M))).left

abbrev premise := Products.ev (R.source M) (R.branch M) ≫ R.branchValue M
abbrev motive := pullback.snd (R.parameter M) (D.input M) ≫ D.read M

theorem enter_trivial : trivialCofibrations _ (R.enter M) := by
  obtain ⟨c,w⟩ := (mem_trivialCofibrations_iff _).mp (R.atName_trivial (D.base M))
  have : Mono (R.inclusion M).left := (cof_iff _).mp c
  have : WeakEquivalence (R.inclusion M).left := w
  have fs : Fibration (R.source M) :=
    (fibration_iff _).mpr ((fibrations _).of_isPullback
      (IsPullback.of_hasPullback (D.base M) R.p).flip (mem_fibrations _))
  exact trivial _ _ (fun j => Rows.component _ fs j)
    (fun j => Rows.component _ (D.input_fib M) j)

theorem lifting : CommSq (R.premise M) (R.enter M) M.p (R.motive M) := by
  constructor
  have e : R.branchValue M ≫ M.p = R.branch M ≫ R.test M := pullback.condition.symm
  have h : R.enter M ≫ pullback.snd (R.parameter M) (D.input M) =
      pullback.snd (R.parameter M) (R.source M) ≫ R.atName (D.base M) := act_second _ _
  rw [premise,motive,Category.assoc,e,← Category.assoc,Products.ev_over,
    ← Category.assoc (R.enter M),h,Category.assoc]

instance solved : (R.lifting M).HasLift := by
  have := MorphismProperty.hasLiftingProperty_of_wfs _ _ (R.enter_trivial M) (mem_fibrations M.p)
  infer_instance

def extend : pullback (R.parameter M) (D.input M) ⟶ M.E := (R.lifting M).lift

@[reassoc] theorem extend_over : R.extend M ≫ M.p = R.motive M := (R.lifting M).fac_right
@[reassoc] theorem extend_enter : R.enter M ≫ R.extend M = R.premise M := (R.lifting M).fac_left

end Rule
end RSTT.Triangulated.Context
