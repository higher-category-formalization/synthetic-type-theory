import UniverseExtension.Weights
import ReedyModel.Diagonal

/-! The vertical interval is constant in the categorical direction.
Its initial vertex is a generating Reedy acyclic cofibration. -/
open CategoryTheory HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces HigherToposTheory
namespace RSTT.Simplicial.UniverseExtension.Vertical
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
universe u
set_option backward.isDefEq.respectTransparency false

def interval : Double where
  level _ n := Transfer.Arrow n 1
  pull _ b f := f.comp b
  id _ := rfl
  comp _ _ _ _ _ := rfl

def ends : Double where
  level _ _ := Fin 2
  pull _ _ x := x
  id _ := rfl
  comp _ _ _ _ _ := rfl

def vertex (t : Fin 2) {n : ℕ} : Transfer.Arrow n 1 :=
  ⟨fun _ => t,fun _ => Fin.le_refl _⟩

def both : Hom ends interval := ⟨fun t => vertex t,fun _ _ _ => rfl⟩
def start : Hom Families.one interval := ⟨fun _ => vertex 0,fun _ _ _ => rfl⟩

def forget : Double.Equiv (rectangle 0 1) interval where
  hom := ⟨fun z => z.2, fun _ _ _ => rfl⟩
  inv := ⟨fun z => (⟨fun _ => 0,fun _ => Fin.le_refl _⟩,z),fun _ _ _ => rfl⟩
  left _ := Prod.ext (Transfer.Arrow.ext fun _ => (show ∀ i j : Fin 1, i = j by decide) _ _) rfl
  right _ := rfl

theorem at_zero {m n} (x : (hornWall 0 0 0).level m n) :
    x.val.2 = vertex 0 := by
  apply Transfer.Arrow.ext
  intro i
  obtain h|⟨k,h,miss⟩ := x.property
  · obtain ⟨j,h⟩ := h
    exact False.elim (h 0 ((show ∀ i j : Fin 1, i = j by decide) _ _))
  · exact (show ∀ a b : Fin 2, b ≠ 0 → a ≠ b → a = 0 by decide) _ k h (miss i)

def horn : Comparison (hornMap 0 0 0) start where
  source := {
    hom := unique _
    inv := ⟨fun _ => ⟨(⟨fun _ => 0,fun _ => Fin.le_refl _⟩,vertex 0),
      .inr ⟨1,by decide,fun _ => by exact (by decide : (0 : Fin 2) ≠ 1)⟩⟩,fun _ _ _ => rfl⟩
    left := fun z => Subtype.ext (Prod.ext
      (Transfer.Arrow.ext fun _ => (show ∀ i j : Fin 1, i = j by decide) _ _) (at_zero z).symm)
    right := fun _ => rfl }
  target := forget
  comm := at_zero

theorem mono_both : Mono (map (grow.{u} both)) := by
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro m
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro n
  apply (mono_iff_injective _).mpr
  intro x y h
  exact ULift.ext (congrArg (fun a : ULift.{u} (Transfer.Arrow n.unop.len 1) => a.down 0) h)

variable {E B : Double.{u}} {p : Hom E B}

theorem both_fib (hp : Fib p) : Fib (Extension.display both p) :=
  @Weights.fib _ _ _ _ both mono_both p hp

set_option maxHeartbeats 700000 in
theorem start_triv (hp : Fib p) : Triv (Extension.display start p) := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  have h := acyclic_horn c (horn.trans (growComparison start))
  have hm := h.1
  rw [c.cof] at hm
  have : Mono (map (grow.{u} start)) := hm
  refine Weights.triv start ?_ hp
  have hw := h.2
  rw [c.weak] at hw
  exact (HigherToposTheory.BisimplicialReedy.diagramWeakEquivalences_iff_geometric _).mp hw

end RSTT.Simplicial.UniverseExtension.Vertical
