import HornLifts.Action
import HigherToposTheory.Chapter3.SharpMappingFibration

/-! # The subspace of families of maps preserving local horn witnesses

Use Cartesian orientation throughout. Passing to the opposite base gives
the actual mapping spaces between the natural objects of the covariant
presentation. The unmarked source allows arbitrary maps over the base.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet HigherToposTheory
open scoped Simplicial

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts.Higher
open MarkedSSet

set_option backward.isDefEq.respectTransparency false

variable {B X Y K : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B}
  (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)

abbrev natObj (hp : IsCartesianFibration p) := MarkedSSetOver.mk (natural p hp) p
abbrev bare (p : X ⟶ B) := MarkedSSetOver.mk (flat.obj X) p

def addMarks : bare p ⟶ natObj hp :=
  Over.homMk ((flatHomEquiv _ (natural p hp)).symm (𝟙 X))
    (MarkedSSet.hom_ext (Category.id_comp _))

abbrev Maps := (sharpMapOver (natObj hp) (natObj hq) : SSet.{u})
abbrev All (p : X ⟶ B) := (sharpMapOver (bare p) (natObj hq) : SSet.{u})

def forget : Maps hp hq ⟶ All hq p :=
  sharpMapOverPrecomp (addMarks hp) (natObj hq)

def ev {A C : MarkedSSetOver B} (f : K ⟶ (sharpMapOver A C : SSet.{u})) :
    K ⊗ A.left.obj ⟶ C.left.obj := (sharpMapOverEquiv K A C f).1.hom

private theorem ev_flat {A C : MarkedSSetOver B} (f : K ⟶ (sharpMapOver A C : SSet.{u})) :
    (flatMapOverEquiv K A C (f ≫ (sharpMapOver A C).ι)).1.hom = ev f := by
  rw [flatMapOverEquiv_comp_sharpMapOver_ι]
  change (𝟙 K ▷ A.left.obj) ≫ ev f = _
  simp

theorem ev_forget (f : K ⟶ Maps hp hq) : ev (f ≫ forget hp hq) = ev f := by
  rw [← ev_flat, forget, Category.assoc, sharpMapOverPrecomp_ι, ← Category.assoc,
    flatMapOverEquiv_comp_precomp]
  change (K ◁ 𝟙 X) ≫ _ = _
  rw [whiskerLeft_id, Category.id_comp]
  exact ev_flat f

theorem ev_injective {A C : MarkedSSetOver B} :
    Function.Injective (ev (A := A) (C := C) (K := K)) :=
  fun _ _ h => (sharpMapOverEquiv K A C).injective
    (Subtype.ext (MarkedSSet.hom_ext h))

instance forget_mono : Mono (forget hp hq) where
  right_cancellation {K} f g H := by
    apply ev_injective
    rw [← ev_forget hp hq f, ← ev_forget hp hq g, H]

include hp in
theorem local_cart (e : Δ[1] ⟶ X) : Local p e ↔ IsCartesianEdge p e := by
  have : InnerFibration p := hp.innerFibration
  exact (local_iff p e).trans
    ⟨hp.isCartesianEdge_of_isLocallyCartesianEdge, IsCartesianEdge.isLocallyCartesianEdge⟩

open scoped SSet.modelCategoryQuillen in
theorem forget_fibration : HomotopicalAlgebra.Fibration (forget hp hq) := by
  apply fibration_sharpMapOverPrecomp_natural _ _ hq
  change Mono (𝟙 X)
  infer_instance

theorem vertical (f : K ⟶ All hq p) (d : Δ[1] ⟶ K) (x : X _⦋0⦌) :
    IsCartesianEdge q (lift d (SSet.const x) ≫ ev f) := by
  apply (sharpMapOverEquiv K (bare p) (natObj hq) f).1.map_mem
  refine ⟨trivial, ?_⟩
  change (lift d (SSet.const x) ≫ snd K X) ∈ (flat.obj X).marked
  rw [lift_snd]
  exact ⟨x, rfl⟩

private theorem firstDegZero :
    stdSimplex.δ.{u} (2 : Fin 3) ≫ stdSimplex.σ 0 =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ 1 := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  congr 1
  decide

private theorem deg (v : Δ[0] ⟶ X) :
    stdSimplex.σ (0 : Fin 1) ≫ v = SSet.const (SSet.yonedaEquiv v) := by
  have h : v = SSet.const (SSet.yonedaEquiv v) := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  exact (congrArg (stdSimplex.σ (0 : Fin 1) ≫ ·) h).trans (SSet.comp_const _ _)

def Preserves (f : K ⟶ All hq p) : Prop :=
  ∀ k : K _⦋0⦌, ∀ e : Δ[1] ⟶ X, Local p e → Local q (lift (SSet.const k) e ≫ ev f)

theorem mixed_of (f : K ⟶ All hq p) (d : Δ[1] ⟶ K) (e : Δ[1] ⟶ X)
    (he : ∀ k : K _⦋0⦌, IsCartesianEdge q (lift (SSet.const k) e ≫ ev f)) :
    IsCartesianEdge q (lift d e ≫ ev f) := by
  let t := lift (stdSimplex.σ 0 ≫ d) (stdSimplex.σ 1 ≫ e) ≫ ev f
  have last : IsCartesianEdge q (stdSimplex.δ 0 ≫ t) := by
    unfold t
    rw [← Category.assoc, comp_lift, ← Category.assoc, ← Category.assoc _ _ e,
      lastDegZero, lastDegOne, Category.id_comp, Category.assoc, deg]
    exact vertical hq f _ _
  have first : IsCartesianEdge q (stdSimplex.δ 2 ≫ t) := by
    unfold t
    rw [← Category.assoc, comp_lift, ← Category.assoc, ← Category.assoc _ _ e,
      firstDegZero, show stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ 1 = 𝟙 _ from faceDeg 1,
      Category.id_comp, Category.assoc, deg]
    exact he _
  have mid := (hq.isCartesianEdge_first_iff_long t last).mp first
  unfold t at mid
  rwa [← Category.assoc, comp_lift, ← Category.assoc, ← Category.assoc _ _ e,
    middleDeg, middleDeg, Category.id_comp, Category.id_comp] at mid

include hp in
/-- Testing only vertices implies the condition on moving parameters.
The last side of a triangle is a vertical equivalence. -/
theorem mixed (f : K ⟶ All hq p) (hf : Preserves hq f)
    (d : Δ[1] ⟶ K) (e : Δ[1] ⟶ X) (he : IsCartesianEdge p e) :
    IsCartesianEdge q (lift d e ≫ ev f) := by
  exact mixed_of hq f d e fun k =>
    (local_cart hq _).mp (hf k e ((local_cart hp _).mpr he))

theorem ev_over (f : K ⟶ All hq p) : ev f ≫ q = snd K X ≫ p := by
  have h := congrArg MarkedSSet.Hom.hom (sharpMapOverEquiv K (bare p) (natObj hq) f).2
  exact h

def mark (f : K ⟶ All hq p) (hf : Preserves hq f) : K ⟶ Maps hp hq :=
  (sharpMapOverEquiv K (natObj hp) (natObj hq)).symm
    ⟨{ hom := ev (A := bare p) f
       map_mem := fun {e} he => by
         change IsCartesianEdge q (e ≫ ev f)
         have H := mixed hp hq f hf (e ≫ fst K X) (e ≫ snd K X) he.2
         have w : lift (e ≫ fst K X) (e ≫ snd K X) = e := by
           rw [← comp_lift, lift_fst_snd]
           exact Category.comp_id _
         rwa [w] at H },
     MarkedSSet.hom_ext (ev_over hq f)⟩

theorem image_iff (f : K ⟶ All hq p) :
    (∃! g : K ⟶ Maps hp hq, g ≫ forget hp hq = f) ↔ Preserves hq f := by
  constructor
  · rintro ⟨g, rfl, _⟩ k e he
    rw [ev_forget, local_cart hq]
    apply (sharpMapOverEquiv K (natObj hp) (natObj hq) g).1.map_mem
    refine ⟨trivial, ?_⟩
    change IsCartesianEdge p (lift (SSet.const k) e ≫ snd K X)
    rw [lift_snd]
    exact (local_cart hp _).mp he
  · intro hf
    have h : mark hp hq f hf ≫ forget hp hq = f := by
      apply ev_injective
      rw [ev_forget, ev, mark, Equiv.apply_symm_apply]
    exact ⟨_, h, fun g hg => (cancel_mono (forget hp hq)).mp (hg.trans h.symm)⟩

include hp in
open scoped SSet.modelCategoryQuillen in
/-- Preservation can also be tested after an anodyne restriction of
the parameter. In particular it is invariant under paths. -/
theorem restrict_iff {L : SSet.{u}} {i : L ⟶ K} (hi : anodyneExtensions i)
    (f : K ⟶ All hq p) : Preserves hq (i ≫ f) ↔ Preserves hq f := by
  rw [← image_iff hp hq, ← image_iff hp hq]
  constructor
  · rintro ⟨g, w, _⟩
    let sq : CommSq g i (forget hp hq) f := ⟨w⟩
    obtain ⟨⟨d⟩⟩ := (hi (forget hp hq) ((HomotopicalAlgebra.fibration_iff _).mp
      (forget_fibration hp hq))).sq_hasLift sq
    exact ⟨d.l, d.fac_right, fun h wh =>
      (cancel_mono (forget hp hq)).mp (wh.trans d.fac_right.symm)⟩
  · rintro ⟨g, rfl, _⟩
    exact ⟨i ≫ g, Category.assoc _ _ _, fun h wh =>
      (cancel_mono (forget hp hq)).mp (wh.trans (Category.assoc _ _ _).symm)⟩

section Covariant

open LeanFormalizations.Quasicategories (opEdgeMap opEdgeMap_comp)
open RSTT.Grothendieck.Dual
variable (a : IsCocartesianFibration p) (b : IsCocartesianFibration q)

/-- Evaluate a family of arbitrary maps at a vertex and return to
cocartesian orientation. -/
def atVertex (f : K ⟶ All (q := opFunctor.map q) b (opFunctor.map p)) (k : K _⦋0⦌) :
    X ⟶ Y :=
  (opEquivalence.functor.map_surjective (X := X) (Y := Y)
    (lift (SSet.const k) (𝟙 X.op) ≫ ev f)).choose

theorem op_atVertex (f : K ⟶ All (q := opFunctor.map q) b (opFunctor.map p)) (k : K _⦋0⦌) :
    opFunctor.map (atVertex b f k) = lift (SSet.const k) (𝟙 X.op) ≫ ev f :=
  (opEquivalence.functor.map_surjective (X := X) (Y := Y)
    (lift (SSet.const k) (𝟙 X.op) ≫ ev f)).choose_spec

theorem over (f : K ⟶ All (q := opFunctor.map q) b (opFunctor.map p)) (k : K _⦋0⦌) :
    atVertex b f k ≫ q = p := by
  apply opEquivalence.functor.map_injective
  change opFunctor.map _ = opFunctor.map p
  rw [Functor.map_comp, op_atVertex, Category.assoc,
    ev_over (q := opFunctor.map q) b f, ← Category.assoc, lift_snd, Category.id_comp]

theorem op_atVertex_edge (f : K ⟶ All (q := opFunctor.map q) b (opFunctor.map p))
    (k : K _⦋0⦌) (d : Δ[1] ⟶ X.op) :
    d ≫ opFunctor.map (atVertex b f k) = lift (SSet.const k) d ≫ ev f := by
  rw [op_atVertex, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]

/-- A family in the unrestricted mapping space factors uniquely through
the enriched Hom precisely when each vertex acts on dependent sections
in every context. -/
theorem sections_iff (f : K ⟶ All (q := opFunctor.map q) b (opFunctor.map p)) :
    (∃! g : K ⟶ (sharpMapOver (naturalObject p a).down.obj
        (naturalObject q b).down.obj : SSet.{u}),
      g ≫ forget (p := opFunctor.map p) (q := opFunctor.map q) a b = f) ↔
    ∀ (k : K _⦋0⦌) {T : SSet.{u}} (r : Request (opFunctor.map p) T) (s : Section r),
      ∃ t : Section (pushRequest (over b f k) r), t.hom = s.hom ≫ opFunctor.map (atVertex b f k) := by
  refine (image_iff (p := opFunctor.map p) (q := opFunctor.map q) a b f).trans ?_
  constructor
  · intro h k
    apply (preserves_iff a b (over b f k)).mp
    intro e he
    rw [IsCocartesianEdge, opEdgeMap_comp, op_atVertex_edge]
    exact (local_cart (p := opFunctor.map q) b _).mp
      (h k _ ((local_cart (p := opFunctor.map p) a _).mpr he))
  · intro h k d hd
    rw [← op_atVertex_edge]
    exact MapOver.carries ⟨atVertex b f k, over b f k, (preserves_iff a b (over b f k)).mpr (h k)⟩
      a b d hd

end Covariant

end RSTT.Grothendieck.HornLifts.Higher
