import TriangulatedModel.SetPaths
import TriangulatedModel.ContextUniverse

/-! # The interval as a small family with its actual identity types -/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory


namespace A2
variable {X Y : Cubes.{u}}

def axis : Display.{u} := ⟨_,_,terminal.from interval,Interval.fibrant⟩

def I (X : Cubes.{u}) : Family X := ⟨axis,terminal.from X⟩

theorem small : axis.{u+1}.Bounded := by
  intro j y
  exact small_of_injective (f := fun a => (show Interval.Value.{u+1} j.1.unop from a.1).down)
    (fun _ _ h => Subtype.ext (ULift.ext h))

def value (i : X ⟶ interval) : (I X).Value := ⟨i,terminalIsTerminal.hom_ext _ _⟩

def lo (X : Cubes.{u}) : X ⟶ interval where
  app P := { app := fun _ => ↾fun _ => (⊥ : Interval.Value P.unop), naturality := by intros; rfl }
  naturality := by intros; rfl

def hi (X : Cubes.{u}) : X ⟶ interval where
  app P := { app := fun _ => ↾fun _ => (⊤ : Interval.Value P.unop), naturality := by intros; rfl }
  naturality := by intros; rfl

variable (i j : X ⟶ interval)

def meet : X ⟶ interval where
  app P :=
    { app := fun d => ↾fun x => show Interval.Value P.unop from (i.app P).app d x ⊓
        (show Interval.Value P.unop from (j.app P).app d x)
      naturality := by
        intro d e a
        ext x
        exact congrArg₂ (· ⊓ · : Interval.Value P.unop → _ → _)
          (ConcreteCategory.congr_hom ((i.app P).naturality a) x)
          (ConcreteCategory.congr_hom ((j.app P).naturality a) x) }
  naturality := by
    intro P Q f
    ext d x
    exact congrArg₂ (· ⊓ · : Interval.Value Q.unop → _ → _)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (i.naturality f) d) x)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (j.naturality f) d) x)

def join : X ⟶ interval where
  app P :=
    { app := fun d => ↾fun x => show Interval.Value P.unop from (i.app P).app d x ⊔
        (show Interval.Value P.unop from (j.app P).app d x)
      naturality := by
        intro d e a
        ext x
        exact congrArg₂ (· ⊔ · : Interval.Value P.unop → _ → _)
          (ConcreteCategory.congr_hom ((i.app P).naturality a) x)
          (ConcreteCategory.congr_hom ((j.app P).naturality a) x) }
  naturality := by
    intro P Q f
    ext d x
    exact congrArg₂ (· ⊔ · : Interval.Value Q.unop → _ → _)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (i.naturality f) d) x)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (j.naturality f) d) x)

abbrev Id := (I X).identity (value i) (value j)
abbrev Le := Id (meet i j) i

theorem equal (p : (Id i j).Value) : i = j := by
  have h : Contracts.src axis.{u}.p = Contracts.tgt axis.p :=
    SetPaths.same (S := Interval.names) (terminal.from _)
  exact ((I X).path_left (value i) (value j) p).symm.trans
    ((congrArg (p.val ≫ ·) h).trans ((I X).path_right (value i) (value j) p))

theorem unique (p q : (Id i j).Value) : p = q := by
  have h : Mono (Contracts.src axis.{u}.p) :=
    SetPaths.mono (S := Interval.names) (terminal.from _)
  apply Subtype.ext
  apply (cancel_mono (Contracts.src axis.p)).mp
  exact ((I X).path_left (value i) (value j) p).trans ((I X).path_left (value i) (value j) q).symm

def proof (h : i = j) : (Id i j).Value := by
  subst j
  exact (I X).refl (value i)

theorem meet_pull (f : Y ⟶ X) : f ≫ meet i j = meet (f ≫ i) (f ≫ j) := rfl
theorem join_pull (f : Y ⟶ X) : f ≫ join i j = join (f ≫ i) (f ≫ j) := rfl

def Below := ∀ P d x, (show Interval.Value P.unop from (i.app P).app d x) ≤
    (show Interval.Value P.unop from (j.app P).app d x)

theorem order : Nonempty (Le i j).Value ↔ Below i j := by
  constructor
  · rintro ⟨p⟩ P d x
    apply inf_eq_left.mp
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (equal _ _ p) P) d) x
  · intro h
    refine ⟨proof _ _ ?_⟩
    ext P d x
    exact inf_eq_left.mpr (h P d x)

end A2
end RSTT.Triangulated.Context
