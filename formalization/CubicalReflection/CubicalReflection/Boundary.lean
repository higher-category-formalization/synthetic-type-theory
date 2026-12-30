import CubicalReflection.Exact

/-! Relative lifting at every horizontal cube and vertical boundary.
The display can have many distinct sections, even over a single name. -/

open CategoryTheory Limits Opposite HomotopicalAlgebra HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen
namespace TinyInterval.Derived.Test
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

/-- A fixed lower arrow is tested against all compatible boundaries. -/
def Fills {E B : SSet.{u}} (p : E ⟶ B) {n : ℕ} (b : Δ[n] ⟶ B) :=
  ∀ t : (∂Δ[n] : SSet.{u}) ⟶ E, t ≫ p = ∂Δ[n].ι ≫ b →
    ∃ a : Δ[n] ⟶ E, ∂Δ[n].ι ≫ a = t ∧ a ≫ p = b

theorem relative {E B X D : SSet.{u}} {p : E ⟶ B} {b : X ⟶ B}
    {r : D ⟶ E} {s : D ⟶ X} (pb : IsPullback r s p b) :
    (MorphismProperty.monomorphisms SSet).rlp s ↔
    ∀ (n : ℕ) (x : Δ[n] ⟶ X), Fills p (x ≫ b) := by
  rw [SSet.rlp_monomorphisms]
  constructor
  · intro h n x t e
    have := h _ (SSet.modelCategoryQuillen.boundary_ι_mem_I n)
    let y := pb.lift t (∂Δ[n].ι ≫ x) (by rw [Category.assoc]; exact e)
    let sq : CommSq y ∂Δ[n].ι s x := ⟨pb.lift_snd ..⟩
    exact ⟨sq.lift ≫ r, by rw [← Category.assoc, sq.fac_left]; exact pb.lift_fst ..,
      by rw [Category.assoc,pb.w,← Category.assoc,sq.fac_right]⟩
  · rintro _ _ _ _ ⟨n⟩
    rename_i h
    constructor
    intro t x sq
    obtain ⟨a,ha,hb⟩ := h n x (t ≫ r) (by rw [Category.assoc,pb.w,← Category.assoc,
      sq.w,Category.assoc])
    refine ⟨⟨⟨pb.lift a x hb, ?_,pb.lift_snd ..⟩⟩⟩
    apply pb.hom_ext
    · rw [Category.assoc,pb.lift_fst,ha]
    · rw [Category.assoc,pb.lift_snd,sq.w]

variable {E B X Y : Cubes.{u}} (p : E ⟶ B) (b : X ⟶ B)

def Good := ∀ (P : Shapeᵒᵖ) (n : ℕ) (x : Δ[n] ⟶ X.obj P), Fills (p.app P) (x ≫ b.app P)

def OnCubes := ∀ (m n : ℕ) (x : Δ[n] ⟶ X.obj (op (Shape.cube m))),
  Fills (p.app (op (Shape.cube m))) (x ≫ b.app (op (Shape.cube m)))

theorem cubes : OnCubes p b ↔ Good p b := by
  refine ⟨?_, fun h m => h _⟩
  intro h P n x t e
  obtain ⟨m,s,r,hid⟩ := P.unop.retract
  obtain ⟨a,ha,hb⟩ := h m n (x ≫ X.map r.op) (t ≫ E.map r.op) (by
    rw [Category.assoc,p.naturality,← Category.assoc,e,Category.assoc,Category.assoc,
      Category.assoc,b.naturality])
  have inv (A : Cubes.{u}) : A.map r.op ≫ A.map s.op = 𝟙 (A.obj P) := by
    rw [← A.map_comp, ← op_comp,hid]
    exact A.map_id _
  exact ⟨a ≫ E.map s.op, by rw [← Category.assoc,ha,Category.assoc,inv,Category.comp_id],
    by rw [Category.assoc,p.naturality,← Category.assoc,hb,Category.assoc,← b.naturality,
      Category.assoc,← Category.assoc (X.map r.op),inv,Category.id_comp]⟩

theorem good_iff [Fibration p] :
    Good p b ↔ trivialFibrations _ (pullback.snd p b) := by
  have pb := IsPullback.of_hasPullback p b
  have fib : Fibration (pullback.snd p b) :=
    (fibration_iff _).mpr ((fibrations _).of_isPullback pb (mem_fibrations p))
  rw [mem_trivialFibrations_iff, and_iff_right fib, weak_iff]
  apply forall_congr'
  intro i
  have k := Rows.component _ fib i
  rw [← and_iff_right (b := WeakEquivalence ((pullback.snd p b).app i)) k, ← mem_trivialFibrations_iff, ← cofibrations_rlp,
    SSet.modelCategoryQuillen.cofibrations_eq]
  exact (relative (pb.map ((evaluation _ SSet.{u}).obj i))).symm

theorem relift [Fibration p] (h : OnCubes p b) {K L : Cubes.{u}} (i : K ⟶ L) [Mono i]
    (k : K ⟶ E) (l : L ⟶ X) (comm : k ≫ p = i ≫ l ≫ b) :
    ∃ a : L ⟶ E, i ≫ a = k ∧ a ≫ p = l ≫ b := by
  have w := (good_iff p b).mp ((cubes p b).mp h)
  rw [← cofibrations_rlp] at w
  have := w i ((cofibration_iff _).mp ((cof_iff i).mpr inferInstance))
  let t := pullback.lift k (i ≫ l) (comm.trans (Category.assoc _ _ _).symm)
  let sq : CommSq t i (pullback.snd p b) l := ⟨pullback.lift_snd ..⟩
  exact ⟨sq.lift ≫ pullback.fst _ _, by rw [← Category.assoc,sq.fac_left]; exact pullback.lift_fst ..,
    by rw [Category.assoc,pullback.condition,← Category.assoc,sq.fac_right]⟩

end
end TinyInterval.Derived.Test
