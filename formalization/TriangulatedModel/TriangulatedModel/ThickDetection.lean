import TriangulatedModel.ThickPower

/-!
# Flat tests on the enlarged site

All weak equivalences are injective or Kan–Quillen weak equivalences.
The detection proof uses the ordinary retract, so it sees all vertical
simplices even in the presence of the new substitutions.
-/
open CategoryTheory Opposite TinyInterval.Derived
open scoped Simplicial
namespace RSTT.IntervalSite
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory

abbrev point : Spaces.{u} ⥤ SSet.{u} := (evaluation _ _).obj (op unit)
abbrev constSpace : SSet.{u} ⥤ Spaces.{u} := Functor.const _
abbrev flat := point.{u} ⋙ constSpace
abbrev bits : SSet.{u} := (Functor.const _).obj (ULift.{u} (Fin 2))

def endpoints : bits.{u} ≅ point.obj interval where
  hom := { app := fun _ => ↾fun x => ULift.up (global.symm x.down), naturality := by intros; rfl }
  inv := { app := fun _ => ↾fun x => ULift.up (global x.down), naturality := by intros; rfl }
  hom_inv_id := by ext d x; exact ULift.ext (global.apply_symm_apply x.down)
  inv_hom_id := by ext d x; exact ULift.ext (global.symm_apply_apply x.down)

def flatEndpoints : constSpace.obj bits.{u} ≅ flat.obj interval :=
  constSpace.mapIso endpoints

def counit : flat.{u} ⟶ 𝟭 Spaces.{u} where
  app X :=
    { app := fun P => X.map (toPoint P.unop).op
      naturality := by
        intro P Q f
        change 𝟙 _ ≫ _ = _ ≫ X.map f
        rw [Category.id_comp,← X.map_comp]
        exact congrArg X.map (congrArg Quiver.Hom.op (toPoint_unique (f.unop ≫ toPoint P.unop)).symm) }
  naturality := by
    intro X Y f
    ext P : 2
    exact (f.naturality (toPoint P.unop).op).symm

def powerN (n : ℕ) : Spaces.{u} ⥤ Spaces.{u} :=
  Nat.rec (motive := fun _ => Spaces.{u} ⥤ Spaces.{u}) (𝟭 _) (fun _ F => shift ⋙ F) n

variable {X Y : Spaces.{u}}

theorem cube_detection (f : X ⟶ Y) :
    WeakEquivalence f ↔ ∀ n, WeakEquivalence (f.app (op (cube n))) := by
  rw [weak_iff]
  refine ⟨fun h n => h _, ?_⟩
  intro h P
  obtain ⟨n,s,r,e⟩ := retract P.unop
  have inv (A : Spaces.{u}) : A.map r.op ≫ A.map s.op = 𝟙 (A.obj P) := by
    rw [← A.map_comp, ← op_comp, e]
    exact A.map_id _
  let k : RetractArrow (f.app P) (f.app (op (cube n))) :=
    { i := Arrow.homMk (X.map r.op) (Y.map r.op) (f.naturality r.op)
      r := Arrow.homMk (X.map s.op) (Y.map s.op) (f.naturality s.op)
      retract := by
        ext : 1
        · exact inv X
        · exact inv Y }
  rw [weakEquivalence_iff]
  exact (weakEquivalences SSet).of_retract k ((weakEquivalence_iff _).mp (h n))

theorem flat_weak (f : X ⟶ Y) :
    WeakEquivalence (flat.map f) ↔ WeakEquivalence (point.map f) := by
  rw [weak_iff]
  exact ⟨fun h => h (op unit), fun h _ => h⟩

theorem point_cube (f : X ⟶ Y) (n : ℕ) :
    WeakEquivalence (point.map ((powerN n).map f)) ↔ WeakEquivalence (f.app (op (cube n))) := by
  induction n generalizing X Y with
  | zero => exact Iff.rfl
  | succ n ih => exact ih (shift.map f)

theorem separate (f : X ⟶ Y) :
    WeakEquivalence f ↔ ∀ n, WeakEquivalence (flat.map ((powerN n).map f)) := by
  rw [cube_detection]
  exact forall_congr' fun n => ((flat_weak _).trans (point_cube f n)).symm

def constI (X : Spaces.{u}) : X ⟶ shift.obj X where
  app P := X.map (drop P.unop).op
  naturality := by
    intro P Q i
    change _ = _ ≫ X.map (extend.map i.unop).op
    rw [← X.map_comp, ← X.map_comp]
    rfl

theorem collapse_eq (P : Object) :
    (toPoint P).op ≫ (drop P).op = (toPoint (next P)).op :=
  congrArg Quiver.Hom.op (toPoint_unique _)

theorem discrete_iff (X : Spaces.{u}) :
    WeakEquivalence (counit.app X) ↔ WeakEquivalence (constI X) := by
  constructor
  · intro h
    rw [weak_iff] at h ⊢
    intro P
    have a : WeakEquivalence (X.map (toPoint P.unop).op) := h P
    have b : WeakEquivalence (X.map (toPoint (next P.unop)).op) := h (op (next P.unop))
    exact weakEquivalence_of_precomp_of_fac
      ((X.map_comp (toPoint P.unop).op (drop P.unop).op).symm.trans
        (congrArg X.map (collapse_eq P.unop)))
  · intro h
    rw [cube_detection] at h ⊢
    intro n
    change WeakEquivalence (X.map (toPoint (cube n)).op)
    induction n with
    | zero =>
      have e : (toPoint (cube 0)).op = 𝟙 (op unit) :=
        congrArg Quiver.Hom.op (toPoint_unique (𝟙 unit)).symm
      rw [e, X.map_id]
      change WeakEquivalence (𝟙 (X.obj (op unit)))
      infer_instance
    | succ n ih =>
      change WeakEquivalence (X.map (toPoint (next (cube n))).op)
      rw [← collapse_eq, X.map_comp]
      have b : WeakEquivalence (X.map (drop (cube n)).op) := h n
      infer_instance

end
end RSTT.IntervalSite
