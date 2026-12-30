import CubicalReflection.Fibrancy

/-! Three independent tests on names, with witnesses over the original
parameters. The displays are inputs. Their geometric interpretations can
be checked separately without changing the classifier. -/

open CategoryTheory Limits HomotopicalAlgebra
namespace TinyInterval.Derived
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- A fibrant subobject of the universe of names. -/
structure Filter (U : Cubes.{u}) where
  obj : Cubes.{u}
  incl : obj ⟶ U
  mono : Mono incl
  fib : Fibration incl

namespace Filter
attribute [instance] mono fib
variable {U X : Cubes.{u}} (A B : Filter U)

def accepts (b : X ⟶ U) := ∃ c : X ⟶ A.obj, c ≫ A.incl = b

theorem unique {a b : X ⟶ A.obj} (h : a ≫ A.incl = b ≫ A.incl) : a = b :=
  (cancel_mono A.incl).mp h

theorem fibrant [IsFibrant U] : IsFibrant A.obj := isFibrant_of_fibration A.incl

def inter : Filter U where
  obj := pullback A.incl B.incl
  incl := pullback.snd _ _ ≫ B.incl
  mono := inferInstance
  fib := by
    have : Fibration (pullback.snd A.incl B.incl) := (fibration_iff _).mpr
      ((fibrations _).of_isPullback (.of_hasPullback _ _) (mem_fibrations _))
    infer_instance

theorem inter_iff (b : X ⟶ U) : (A.inter B).accepts b ↔ A.accepts b ∧ B.accepts b := by
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨⟨c ≫ pullback.fst _ _, by rw [Category.assoc,pullback.condition];rfl⟩,
      ⟨c ≫ pullback.snd _ _,Category.assoc ..⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨c,hc⟩⟩
    refine ⟨pullback.lift a c (ha.trans hc.symm), ?_⟩
    change _ ≫ pullback.snd A.incl B.incl ≫ B.incl = b
    rw [← Category.assoc,pullback.lift_snd,hc]

end Filter

/-- The arity counts horizontal interval variables. -/
structure Condition (U : Cubes.{u}) (n : ℕ) where
  total : Cubes.{u}
  display : total ⟶ (Tiny.P n).obj U
  fib : Fibration display

namespace Condition
attribute [instance] fib
variable {U X : Cubes.{u}} {n : ℕ} (q : Condition U n)

def passes (b : X ⟶ U) := Test.OnCubes q.display ((Tiny.P n).map b)

def filter : Filter U :=
  ⟨_, Tiny.forget n q.display, inferInstance, Tiny.accepted_fibration n q.display⟩

theorem criterion (b : X ⟶ U) : q.filter.accepts b ↔ q.passes b :=
  Tiny.classification n q.display b

theorem lift (b : X ⟶ U) (h : q.passes b) :
    ∃ a : (Tiny.P n).obj X ⟶ q.total, a ≫ q.display = (Tiny.P n).map b := by
  obtain ⟨c,e⟩ := Tiny.exists_witness n q.display b h
  exact ⟨Tiny.untranspose n q.display c, (Tiny.over n q.display c).trans
    (congrArg (Tiny.P n).map e)⟩

theorem extensions (b : X ⟶ U) (h : q.passes b) :
    trivialFibrations _ (pullback.snd (Tiny.witness n q.display) b) :=
  Tiny.witnesses n q.display b h

end Condition

/-- The three arities in LICS 2026 §4. The conditions should test
complete simplicial fibers, inner horns and coherent local lifting. -/
structure Tests (U : Cubes.{u}) where
  fibers : Condition U 0
  inner : Condition U 2
  localLifts : Condition U 1

namespace Tests
variable {U X : Cubes.{u}} (T : Tests U)

def filter := T.fibers.filter.inter (T.inner.filter.inter T.localLifts.filter)

def passes (b : X ⟶ U) := T.fibers.passes b ∧ T.inner.passes b ∧ T.localLifts.passes b

theorem classification (b : X ⟶ U) : T.filter.accepts b ↔ T.passes b := by
  rw [filter,Filter.inter_iff,Filter.inter_iff,Condition.criterion,
    Condition.criterion,Condition.criterion]
  rfl

theorem generic : T.passes T.filter.incl :=
  (T.classification _).mp ⟨𝟙 _,Category.id_comp _⟩

theorem coherent (b : X ⟶ U) (h : T.filter.accepts b) :
    ∃ a : power.obj X ⟶ T.localLifts.total, a ≫ T.localLifts.display = power.map b :=
  T.localLifts.lift b ((T.classification b).mp h).2.2

theorem coherent_relative (b : X ⟶ U) (h : T.filter.accepts b) :
    trivialFibrations _ (pullback.snd (Tiny.witness 1 T.localLifts.display) b) :=
  T.localLifts.extensions b ((T.classification b).mp h).2.2

end Tests
end
end TinyInterval.Derived
