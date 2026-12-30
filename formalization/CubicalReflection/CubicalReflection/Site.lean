module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.LiftingProperties.Adjunction
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-! The site of nonempty finite chains and their products with cubes.
All maps are monotone. The interval variable is horizontal. -/

@[expose] public section
open CategoryTheory Opposite
open scoped Simplicial
namespace TinyInterval.Derived
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false

inductive Shape : Type
  | chain (d : SimplexCategory)
  | next (P : Shape)

namespace Shape

def points : Shape → Type
  | .chain d => Fin (d.len + 1)
  | .next P => points P × Fin 2

instance ordered : (P : Shape) → PartialOrder P.points
  | .chain d => inferInstanceAs (PartialOrder (Fin (d.len + 1)))
  | .next P =>
    letI : PartialOrder P.points := ordered P
    inferInstanceAs (PartialOrder (P.points × Fin 2))

instance : SmallCategory Shape where
  Hom P Q := P.points →o Q.points
  id _ := OrderHom.id
  comp f g := OrderHom.comp g f

def incl : SimplexCategory ⥤ Shape where
  obj d := chain d
  map f := f.toOrderHom

instance : incl.Full where
  map_surjective f := ⟨SimplexCategory.mkHom f, rfl⟩

instance : incl.Faithful where
  map_injective h := SimplexCategory.Hom.ext _ _ h

def interval := chain ⦋1⦌

def extend : Shape ⥤ Shape where
  obj := next
  map {P Q} f := show P.next.points →o Q.next.points from
    ⟨fun x => ((show P.points →o Q.points from f) x.1, x.2),
      fun _ _ h => ⟨(show P.points →o Q.points from f).monotone h.1, h.2⟩⟩

def drop (P : Shape) : P.next ⟶ P :=
  show P.next.points →o P.points from ⟨Prod.fst, fun _ _ h => h.1⟩

def axis (P : Shape) : P.next ⟶ interval :=
  show P.next.points →o interval.points from ⟨Prod.snd, fun _ _ h => h.2⟩

def graph {P : Shape} (a : P ⟶ interval) : P ⟶ P.next :=
  show P.points →o P.next.points from
    ⟨fun x => (x, (show P.points →o interval.points from a) x),
      fun _ _ h => ⟨h, (show P.points →o interval.points from a).monotone h⟩⟩

theorem graph_drop {P : Shape} (a : P ⟶ interval) : graph a ≫ drop P = 𝟙 _ := rfl

theorem graph_axis {P : Shape} (a : P ⟶ interval) : graph a ≫ axis P = a := rfl

theorem lift_graph (P : Shape) : graph (axis P) ≫ extend.map (drop P) = 𝟙 _ := rfl
/-- Cubes form a Cauchy dense subsite. -/
def cube : ℕ → Shape
  | 0 => chain ⦋0⦌
  | n+1 => (cube n).next

private def split (n : ℕ) : chain ⦋n+1⦌ ⟶ (chain ⦋n⦌).next :=
  show Fin (n+2) →o Fin (n+1) × Fin 2 from
  ⟨fun i => (⟨min i.val n, by omega⟩, if i.val ≤ n then 0 else 1), by
    intro i j h
    simp only [Prod.mk_le_mk]
    constructor
    · change min i.val n ≤ min j.val n
      omega
    · split_ifs <;> omega⟩

private def merge (n : ℕ) : (chain ⦋n⦌).next ⟶ chain ⦋n+1⦌ :=
  show Fin (n+1) × Fin 2 →o Fin (n+2) from
  ⟨fun p => if p.2 = 0 then p.1.castSucc else Fin.last _, by
    intro i j h
    obtain ⟨h₁,h₂⟩ := h
    dsimp only
    split_ifs <;> simp only [Fin.le_def, Fin.val_castSucc, Fin.val_last] <;> omega⟩

private theorem split_merge (n : ℕ) : split n ≫ merge n = 𝟙 _ := by
  apply OrderHom.ext
  funext i
  change Fin (n+2) at i
  change (if (if i.val ≤ n then (0 : Fin 2) else 1) = 0
      then (⟨min i.val n, by omega⟩ : Fin (n+1)).castSucc else Fin.last (n+1)) = i
  split_ifs <;> apply Fin.ext <;> simp only [Fin.val_castSucc, Fin.val_last] <;> omega

theorem chain_retract (n : ℕ) : ∃ (s : chain ⦋n⦌ ⟶ cube n)
    (r : cube n ⟶ chain ⦋n⦌), s ≫ r = 𝟙 _ := by
  induction n with
  | zero => exact ⟨𝟙 _, 𝟙 _, rfl⟩
  | succ n ih =>
    obtain ⟨s,r,h⟩ := ih
    refine ⟨split n ≫ extend.map s, extend.map r ≫ merge n, ?_⟩
    rw [Category.assoc, ← Category.assoc (extend.map s), ← extend.map_comp, h,
      extend.map_id, Category.id_comp, split_merge]

theorem retract (P : Shape) : ∃ (n : ℕ) (s : P ⟶ cube n) (r : cube n ⟶ P), s ≫ r = 𝟙 _ := by
  induction P with
  | chain d => exact ⟨d.len, chain_retract _⟩
  | next P ih =>
    obtain ⟨n,s,r,h⟩ := ih
    exact ⟨n+1, extend.map s, extend.map r, by rw [← extend.map_comp, h, extend.map_id]; rfl⟩

end Shape
abbrev Cubes := Shapeᵒᵖ ⥤ SSet.{u}
abbrev Simplices := SimplexCategoryᵒᵖ ⥤ SSet.{u}

abbrev restrict : Cubes.{u} ⥤ Simplices.{u} :=
  (Functor.whiskeringLeft _ _ _).obj Shape.incl.op

abbrev embed : Simplices.{u} ⥤ Cubes.{u} := Shape.incl.op.ran

abbrev inclusion : restrict.{u} ⊣ embed := Shape.incl.op.ranAdjunction SSet.{u}

instance (Y : Simplices.{u}) : IsIso (inclusion.counit.app Y) := by
  unfold inclusion
  infer_instance

abbrev power : Cubes.{u} ⥤ Cubes.{u} :=
  (Functor.whiskeringLeft _ _ _).obj Shape.extend.op

abbrev right : Cubes.{u} ⥤ Cubes.{u} := Shape.extend.op.ran

abbrev tiny : power.{u} ⊣ right := Shape.extend.op.ranAdjunction SSet.{u}

end
end TinyInterval.Derived
