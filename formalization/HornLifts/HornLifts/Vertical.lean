import HornLifts.Diagrams

/-! # Vertical markings on a family

The larger marked slice has the unrestricted mapping space between the
vertically marked presentations. The natural marking enforces precisely
the local horn test at the vertices of such a mapping space.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet HigherToposTheory
open scoped Simplicial

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts.Diagrams
open Higher MarkedSSet
set_option backward.isDefEq.respectTransparency false

variable {B X Y K : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B}
  (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)

def verticalMarks : MarkedSSet.{u} where
  obj := X
  marked := {e | IsCartesianEdge p e ∧ ∃ t : Δ[0] ⟶ B, e ≫ p = stdSimplex.σ 0 ≫ t}
  const_mem x := ⟨hp.isCartesianEdge_const x, SSet.const (p.app _ x), by
    rw [SSet.const_comp, SSet.comp_const]⟩

abbrev presentation := MarkedSSetOver.mk (verticalMarks hp) p

theorem presented : Vertical (B := B) (presentation hp) :=
  ⟨hp, fun _ => Iff.rfl⟩

def fromBare : bare p ⟶ presentation hp :=
  Over.homMk ((flatHomEquiv _ _).symm (𝟙 X)) (MarkedSSet.hom_ext (Category.id_comp _))

def toNatural : presentation hp ⟶ natObj hp :=
  Over.homMk (show verticalMarks hp ⟶ natural p hp from
    ⟨𝟙 X, fun {e} he => by
      erw [Category.comp_id]
      exact he.1⟩) (MarkedSSet.hom_ext (Category.id_comp _))

/-- Any map of underlying families preserves the vertical marking. -/
def arbitrary {f : X ⟶ Y} (w : f ≫ q = p) : presentation hp ⟶ presentation hq :=
  Over.homMk (show verticalMarks hp ⟶ verticalMarks hq from
    ⟨f, fun {e} he => by
      have := hp.innerFibration
      obtain ⟨he,t,ht⟩ := he
      refine ⟨hq.isCartesianEdge_comp_of_comp_eq_const (w.trans (Category.comp_id p).symm)
        he ht, t, ?_⟩
      rwa [Category.assoc, w]⟩) (MarkedSSet.hom_ext w)

abbrev HomSpace := (sharpMapOver (presentation hp) (presentation hq) : SSet.{u})

def compare : HomSpace hp hq ⟶ All hq p :=
  sharpMapOverPrecomp (fromBare hp) (presentation hq) ≫
    MarkedSSet.sharpMapOverPostcomp _ (toNatural hq)

private theorem ev_flat {A C : MarkedSSetOver B} (f : K ⟶ (sharpMapOver A C : SSet.{u})) :
    (flatMapOverEquiv K A C (f ≫ (sharpMapOver A C).ι)).1.hom = ev f := by
  rw [flatMapOverEquiv_comp_sharpMapOver_ι]
  change (𝟙 K ▷ A.left.obj) ≫ ev f = _
  simp

theorem eval_compare (f : K ⟶ HomSpace hp hq) :
    ev (f ≫ compare hp hq) = ev f := by
  rw [compare, ← Category.assoc, ev, sharpMapOverEquiv_comp_postcomp]
  change ev (f ≫ sharpMapOverPrecomp (fromBare hp) (presentation hq)) ≫ 𝟙 Y = _
  erw [Category.comp_id]
  rw [← ev_flat, Category.assoc, sharpMapOverPrecomp_ι, ← Category.assoc,
    flatMapOverEquiv_comp_precomp]
  change (K ◁ 𝟙 X) ≫ _ = _
  rw [whiskerLeft_id, Category.id_comp]
  exact ev_flat f

include hp in
theorem all_vertical (f : K ⟶ All hq p) {e : Δ[1] ⟶ X}
    (he : e ∈ (verticalMarks hp).marked) (d : Δ[1] ⟶ K) :
    lift d e ≫ ev f ∈ (verticalMarks hq).marked := by
  obtain ⟨hc,t,ht⟩ := he
  constructor
  · apply mixed_of hq f
    intro k
    let g := lift (SSet.const k) (𝟙 X) ≫ ev f
    have w : g ≫ q = p := by
      unfold g
      rw [Category.assoc, ev_over, ← Category.assoc, lift_snd, Category.id_comp]
    have := hp.innerFibration
    have h := hq.isCartesianEdge_comp_of_comp_eq_const
      (w.trans (Category.comp_id p).symm) hc ht
    unfold g at h
    rwa [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id] at h
  · refine ⟨t, ?_⟩
    rwa [Category.assoc, ev_over, ← Category.assoc, lift_snd]

def restore (f : K ⟶ All hq p) : K ⟶ HomSpace hp hq :=
  (sharpMapOverEquiv K (presentation hp) (presentation hq)).symm
    ⟨{ hom := ev (A := bare p) (C := natObj hq) f
       map_mem := fun {e} he => by
         have h := all_vertical hp hq f he.2 (e ≫ fst K X)
         have w : lift (e ≫ fst K X) (e ≫ snd K X) = e := by
           rw [← comp_lift, lift_fst_snd]
           exact Category.comp_id _
         change lift (e ≫ fst K X) (e ≫ snd K X) ≫ ev f ∈ (verticalMarks hq).marked at h
         rwa [w] at h },
     MarkedSSet.hom_ext (ev_over hq f)⟩

instance compare_iso : IsIso (compare hp hq) := by
  apply isIso_of_yoneda_map_bijective
  intro K
  constructor
  · intro f g w
    change f ≫ compare hp hq = g ≫ compare hp hq at w
    apply ev_injective
    rw [← eval_compare hp hq f, ← eval_compare hp hq g, w]
  · intro f
    refine ⟨restore hp hq f, ?_⟩
    change restore hp hq f ≫ compare hp hq = f
    apply ev_injective
    rw [eval_compare, restore, ev, Equiv.apply_symm_apply]

section Evaluation
variable {A C : MarkedSSetOver B}

private theorem transpose (f : K ⟶ (sharpMapOver A C : SSet.{u})) :
    (sharpMapOverEquiv K A C f).1 = (β_ A.left (sharp.obj K)).inv ≫
      (markedMapOverEquiv A C _ ((sharpHomEquivMarkedCore K _).symm f)).1 := by
  change _ ≫ _ ≫ 𝟙 C.left = _
  rw [Category.comp_id]

theorem ev_pre {L : SSet.{u}} (i : L ⟶ K) (f : K ⟶ (sharpMapOver A C : SSet.{u})) :
    ev (i ≫ f) = i ▷ A.left.obj ≫ ev f := by
  have w : (sharpHomEquivMarkedCore L (markedMapOver A C)).symm (i ≫ f) =
      sharp.map i ≫ (sharpHomEquivMarkedCore K _).symm f :=
    MarkedSSet.hom_ext (Category.assoc _ _ _)
  unfold ev
  rw [transpose, transpose, w, markedMapOverEquiv_comp,
    ← BraidedCategory.braiding_inv_naturality_left_assoc]
  rfl

theorem ev_unit (f : A ⟶ C) :
    ev (sharpMapOverUnitEquiv A C f) = snd _ _ ≫ f.left.hom := by
  unfold ev
  rw [transpose]
  let t := (markedMapOverEquiv A C (sharp.obj (𝟙_ SSet.{u}))).symm
    ⟨fst _ _ ≫ f.left, by simp [Over.w f]⟩
  have w : (sharpHomEquivMarkedCore _ _).symm (sharpMapOverUnitEquiv A C f) = t :=
    Equiv.symm_apply_apply _ t
  rw [w, show (markedMapOverEquiv A C _ t).1 = fst _ _ ≫ f.left from
    congrArg Subtype.val (Equiv.apply_symm_apply (markedMapOverEquiv A C _) _),
    braiding_inv_fst_assoc]
  rfl

theorem raw_ev {D : SSet.{u}} (f : K ⟶ (sharpMapOver A C : SSet.{u})) (k : K _⦋0⦌) (e : D ⟶ A.left.obj) :
    lift (SSet.const k) e ≫ ev f =
    e ≫ (raw (B := B) (X := A) (Y := C) (ULift.up (f.app _ k))).left.hom := by
  let c : 𝟙_ SSet.{u} ⟶ K := (SSet.unitHomEquiv _).symm k
  let m := (sharpMapOverUnitEquiv A C).symm (c ≫ f)
  have hm : m = raw (B := B) (X := A) (Y := C) (ULift.up (f.app _ k)) := by
    change m = (sharpMapOverUnitEquiv A C).symm ((SSet.unitHomEquiv _).symm (f.app _ k))
    unfold m
    congr 1
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]
    change f.app _ (SSet.unitHomEquiv K c) = _
    rw [show SSet.unitHomEquiv K c = k from Equiv.apply_symm_apply _ k]
  have h := ev_unit m
  rw [show sharpMapOverUnitEquiv A C m = c ≫ f from Equiv.apply_symm_apply _ _, ev_pre] at h
  let z : D ⟶ 𝟙_ SSet.{u} ⊗ A.left.obj := lift (SSet.const PUnit.unit) e
  have hz : z ≫ c ▷ A.left.obj = lift (SSet.const k) e := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerRight_fst, ← Category.assoc, lift_fst]
      rw [lift_fst, SSet.const_comp]
      exact congrArg SSet.const ((SSet.unitHomEquiv _).apply_symm_apply k)
    · rw [Category.assoc, whiskerRight_snd, lift_snd]
      exact (lift_snd _ _).symm
  rw [← hm, ← hz, Category.assoc, h, ← Category.assoc]
  unfold z
  rw [lift_snd]

end Evaluation

/-- Forget the extra marking while staying in the marked slice. -/
def includeMaps : Maps hp hq ⟶ HomSpace hp hq :=
  Higher.forget hp hq ≫ inv (compare hp hq)

theorem families_iff (f : K ⟶ HomSpace hp hq) :
    (∃! g : K ⟶ Maps hp hq, g ≫ includeMaps hp hq = f) ↔
    ∀ k : K _⦋0⦌, Carries (B := B) (presentation hp) (presentation hq)
      (ULift.up (f.app _ k)) := by
  have eq (g : K ⟶ Maps hp hq) :
      g ≫ includeMaps hp hq = f ↔ g ≫ Higher.forget hp hq = f ≫ compare hp hq := by
    rw [← cancel_mono (compare hp hq), includeMaps, Category.assoc,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  simp_rw [eq]
  rw [image_iff]
  unfold Preserves
  rw [eval_compare]
  apply forall_congr'
  intro k
  unfold Carries
  apply forall_congr'
  intro e
  erw [raw_ev (A := presentation hp) (C := presentation hq) f k e]
  rfl

private theorem image_eq {A C : SSet.{u}} (m : A ⟶ C) [Mono m] (R : C _⦋0⦌ → Prop)
    (h : ∀ {T : SSet.{u}} (f : T ⟶ C), (∃! g : T ⟶ A, g ≫ m = f) ↔
      ∀ t : T _⦋0⦌, R (f.app _ t)) : Subcomplex.range m = vertexSpannedSubcomplex R := by
  let U := vertexSpannedSubcomplex R
  apply le_antisymm
  · rw [range_le_vertexSpannedSubcomplex_iff, ← h]
    exact ⟨𝟙 _, Category.id_comp _, fun g w =>
      (cancel_mono m).mp (w.trans (Category.id_comp _).symm)⟩
  · have u : Subcomplex.range U.ι ≤ U := by
      rintro n _ ⟨x,rfl⟩
      exact x.2
    obtain ⟨g,hg,_⟩ := (h U.ι).mpr
      ((range_le_vertexSpannedSubcomplex_iff R U.ι).mp u)
    intro n z hz
    let a : (U : SSet.{u}).obj n := ⟨z,hz⟩
    have w := ConcreteCategory.congr_hom (CategoryTheory.NatTrans.congr_app hg n) a
    exact ⟨g.app n a,w⟩

instance mono_includeMaps : Mono (includeMaps hp hq) := by
  unfold includeMaps
  infer_instance

/-- In the original universe the mapping space of natural objects is
the entire vertex-spanned subcomplex selected by the edge test. -/
theorem map_range :
    Subcomplex.range (includeMaps hp hq) =
      vertexSpannedSubcomplex (X := HomSpace hp hq) (fun z =>
        Carries (B := B) (presentation hp) (presentation hq) (ULift.up z)) :=
  image_eq (includeMaps hp hq) _ (families_iff hp hq)

end RSTT.Grothendieck.HornLifts.Diagrams
