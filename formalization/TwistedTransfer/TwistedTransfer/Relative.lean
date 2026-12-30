module

public import LeanFormalizations.Quasicategories.TwistedArrowHorn
import all LeanFormalizations.Quasicategories.TwistedArrowHorn

/-!
Relative edgewise subdivision. We use the ordinal intersection lemmas
of HCFP's TwistedArrowHorn in this file only. Unlike a lifting problem
against a point, a relative problem must also remember the prescribed
simplex downstairs. We need *both* horns and full boundaries.
-/
open CategoryTheory Limits Opposite SSet AugmentedSimplexCategory
open LeanFormalizations.Quasicategories TwistedArrowHorn
open scoped Simplicial
namespace RSTT.TwistedTransfer
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {X Y : SSet.{u}} {n : ℕ} {S : (Δ[n] : SSet.{u}).Subcomplex}
  {d e : SimplexCategory}

namespace Relative

private abbrev Mem (S : (Δ[n] : SSet.{u}).Subcomplex) (f : e ⟶ ⦋n⦌) :=
  stdSimplex.objEquiv.symm f ∈ S.obj (op e)

private def valAt (w : (S : SSet) ⟶ twistedArrow X) (f : e ⟶ ⦋n⦌) (h : Mem S f) :
    X.obj (op (twistedArrowOrdinal.obj e)) :=
  w.app (op e) ⟨_, h⟩

private theorem mem_pre (f : e ⟶ ⦋n⦌) (h : Mem S f) (p : d ⟶ e) : Mem S (p ≫ f) :=
  S.map p.op h

private theorem val_pre (w : (S : SSet) ⟶ twistedArrow X) (f : e ⟶ ⦋n⦌)
    (h : Mem S f) (p : d ⟶ e) :
    X.map (twistedArrowOrdinal.map p).op (valAt w f h) = valAt w (p ≫ f) (mem_pre f h p) :=
  (ConcreteCategory.congr_hom (w.naturality p.op) ⟨_, h⟩).symm

private structure Data (S : (Δ[n] : SSet.{u}).Subcomplex) (X : SSet.{u}) where
  w : (S : SSet) ⟶ twistedArrow X
  x : X _⦋n⦌
  y : X _⦋n⦌
  l {e : SimplexCategory} (f : e ⟶ ⦋n⦌) (h : Mem S f) :
    X.map (inl' e e).op (valAt w f h) = X.map f.op x
  r {e : SimplexCategory} (f : e ⟶ ⦋n⦌) (h : Mem S f) :
    X.map (inr' e e).op (valAt w f h) = X.map (SimplexCategory.rev.map f).op y

variable (D : Data S X)

/-- The partial value on the two end blocks and all doubled faces. -/
private inductive Piece (D : Data S X) (d : SimplexCategory) :
    (d ⟶ twistedArrowOrdinal.obj ⦋n⦌) → X.obj (op d) → Prop where
  | src (a : d ⟶ ⦋n⦌) : Piece D d (a ≫ inl' _ _) (X.map a.op D.x)
  | tgt (a : d ⟶ ⦋n⦌) : Piece D d (a ≫ inr' _ _) (X.map a.op D.y)
  | face {e : SimplexCategory} (f : e ⟶ ⦋n⦌) [Mono f] (h : Mem S f)
      (a : d ⟶ twistedArrowOrdinal.obj e) :
      Piece D d (a ≫ twistedArrowOrdinal.map f) (X.map a.op (valAt D.w f h))

private theorem unique {a b : d ⟶ twistedArrowOrdinal.obj ⦋n⦌} {x y : X.obj (op d)}
    (ha : Piece D d a x) (hb : Piece D d b y) (he : a = b) : x = y := by
  let : Mono (inl' ⦋n⦌ ⦋n⦌) := inl_mono _
  let : Mono (inr' ⦋n⦌ ⦋n⦌) := inr_mono _
  cases ha <;> cases hb
  · rw [(cancel_mono _).mp he]
  · exact (left_ne_right _ _ he).elim
  · obtain ⟨p, rfl, rfl⟩ := lands_inl_of_twisted_map _ _ _ he
    simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    rename_i f _ h
    exact congrArg (fun z => X.map p.op z) (D.l f h).symm
  · exact (left_ne_right _ _ he.symm).elim
  · rw [(cancel_mono _).mp he]
  · obtain ⟨p, rfl, rfl⟩ := lands_inr_of_twisted_map _ _ _ he
    simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    rename_i f _ h
    exact congrArg (fun z => X.map p.op z) (D.r f h).symm
  · obtain ⟨p, rfl, rfl⟩ := lands_inl_of_twisted_map _ _ _ he.symm
    simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    rename_i f _ h
    exact congrArg (fun z => X.map p.op z) (D.l f h)
  · obtain ⟨p, rfl, rfl⟩ := lands_inr_of_twisted_map _ _ _ he.symm
    simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    rename_i f _ h
    exact congrArg (fun z => X.map p.op z) (D.r f h)
  · obtain ⟨_,p,q,c,h,rfl,rfl⟩ := common_twisted_factor _ _ _ _ he
    simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, val_pre]
    congr 1
    unfold valAt
    exact congrArg (fun z => D.w.app _ z) (Subtype.ext (congrArg stdSimplex.objEquiv.symm h))

private theorem pre {a : d ⟶ twistedArrowOrdinal.obj ⦋n⦌} {x : X.obj (op d)}
    (p : e ⟶ d) (h : Piece D d a x) : Piece D e (p ≫ a) (X.map p.op x) := by
  cases h with
  | src a => simpa using Piece.src (D := D) (p ≫ a)
  | tgt a => simpa using Piece.tgt (D := D) (p ≫ a)
  | face f h a => simpa using Piece.face (D := D) f h (p ≫ a)

private def region : (Δ[n+n+1] : SSet.{u}).Subcomplex where
  obj k := {z | ∃ x, Piece D k.unop (stdSimplex.objEquiv z) x}
  map f _ h := ⟨_,pre D f.unop h.choose_spec⟩

private def glue : (region D : SSet) ⟶ X where
  app k := ↾fun z => Classical.choose (show ∃ x, Piece D k.unop (stdSimplex.objEquiv z.val) x from z.property)
  naturality k l f := by
    ext z
    exact unique D (Classical.choose_spec (show ∃ x, Piece D l.unop
      (stdSimplex.objEquiv ((Δ[n+n+1] : SSet).map f z.val)) x from (region D).map f z.property))
      (pre D f.unop (Classical.choose_spec (show ∃ x, Piece D k.unop (stdSimplex.objEquiv z.val) x from z.property))) rfl

private theorem region_horn {m : ℕ} {i : Fin (m+2)}
    (A : Data (SSet.horn (m+1) i) X) : region A = domain i := by
  apply Subfunctor.ext
  funext k
  ext z
  change (∃ x, Piece A k.unop (stdSimplex.objEquiv z) x) ↔ _
  obtain ⟨a,rfl⟩ := (stdSimplex.objEquiv (n := twistedArrowOrdinal.obj ⦋m+1⦌)).symm.surjective z
  rw [Equiv.apply_symm_apply]
  constructor
  · rintro ⟨x,h⟩
    cases h with
    | src p => exact Cover.mem_domain (.left p)
    | tgt p => exact Cover.mem_domain (.right p)
    | face f h a => exact Cover.mem_domain (.horn f inferInstance h a)
  · intro h
    obtain ⟨c,rfl⟩ := cover_of_mem_domain a h
    cases c with
    | left a => exact ⟨_,.src a⟩
    | right a => exact ⟨_,.tgt a⟩
    | horn f hf hh a => exact ⟨_,.face f hh a⟩

private theorem full {f : d ⟶ ⦋n⦌} (h : Mem S f) :
    Piece D _ (twistedArrowOrdinal.map f) (valAt D.w f h) := by
  have := isSplitEpi_of_epi (factorThruImage f)
  have hi : Mem S (image.ι f) := by
    have t := mem_pre f h (section_ (factorThruImage f))
    simpa only [← image.fac f, IsSplitEpi.id_assoc] using t
  have u := Piece.face (D := D) (image.ι f) hi (twistedArrowOrdinal.map (factorThruImage f))
  simpa only [← Functor.map_comp, val_pre, image.fac] using u

/-- Horizontal action on subdivision. -/
@[expose] public def subdivide (p : X ⟶ Y) : twistedArrow X ⟶ twistedArrow Y :=
  Functor.whiskerLeft twistedArrowOrdinal.op p

private theorem restrict (v : stdSimplex.obj e ⟶ X) (a : d ⟶ e) :
    v.app (op d) (stdSimplex.objEquiv.symm a) = X.map a.op (SSet.yonedaEquiv v) := by
  rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]

private def ofEnds (w : (S : SSet) ⟶ twistedArrow X)
    (x : Δ[n] ⟶ X) (y : Δ[n] ⟶ X.op)
    (hl : w ≫ twistedArrowSource X = S.ι ≫ x)
    (hr : w ≫ twistedArrowTarget X = S.ι ≫ y) : Data S X where
  w := w
  x := SSet.yonedaEquiv x
  y := opObjEquiv (SSet.yonedaEquiv y)
  l f h := (ConcreteCategory.congr_hom (NatTrans.congr_app hl _) ⟨_,h⟩).trans (restrict x f)
  r f h := congrArg opObjEquiv ((ConcreteCategory.congr_hom
    (NatTrans.congr_app hr _) ⟨_,h⟩).trans (restrict y f))

private theorem agrees (p : X ⟶ Y) (z : Δ[n] ⟶ twistedArrow Y)
    (hl : p.app _ D.x = (twistedArrowSource Y).app _ (SSet.yonedaEquiv z))
    (hr : p.app _ D.y = opObjEquiv ((twistedArrowTarget Y).app _ (SSet.yonedaEquiv z)))
    (hw : D.w ≫ subdivide p = S.ι ≫ z) :
    CommSq (glue D) (region D).ι p
      ((SSet.yonedaEquiv (X := Y) (n := twistedArrowOrdinal.obj ⦋n⦌)).symm (SSet.yonedaEquiv (X := twistedArrow Y) z)) := by
  constructor
  ext k v
  have lemma₁ {a : k.unop ⟶ twistedArrowOrdinal.obj ⦋n⦌} {x : X.obj k}
      (h : Piece D k.unop a x) :
      p.app k x = Y.map a.op (show Y.obj (op (twistedArrowOrdinal.obj ⦋n⦌)) from SSet.yonedaEquiv (X := twistedArrow Y) z) := by
    cases h with
    | src a =>
      rw [op_comp, Y.map_comp, ConcreteCategory.comp_apply]
      exact (ConcreteCategory.congr_hom (p.naturality a.op) _).trans (congrArg (fun t => Y.map a.op t) hl)
    | tgt a =>
      rw [op_comp, Y.map_comp, ConcreteCategory.comp_apply]
      exact (ConcreteCategory.congr_hom (p.naturality a.op) _).trans (congrArg (fun t => Y.map a.op t) hr)
    | face f h a =>
      have e : p.app _ (valAt D.w f h) = (twistedArrow Y).map f.op (SSet.yonedaEquiv z) :=
        (ConcreteCategory.congr_hom (NatTrans.congr_app hw _) ⟨_,h⟩).trans (restrict z f)
      rw [op_comp, Y.map_comp, ConcreteCategory.comp_apply]
      exact (ConcreteCategory.congr_hom (p.naturality a.op) _).trans
        (congrArg (fun t => Y.map a.op t) e)
  exact lemma₁ (Classical.choose_spec (show ∃ x, Piece D k.unop (stdSimplex.objEquiv v.val) x from v.property))

/-- The relative form needed for a vertical parameter. For horns the
downstairs map need only be inner fibrant. For matching objects it has
the right lifting property against all monomorphisms. -/
public theorem extend (p : X ⟶ Y)
    (hp : (∀ {K L : SSet.{u}} (j : K ⟶ L), [Mono j] → HasLiftingProperty j p) ∨
      (innerFibrations p ∧ ∃ i : Fin (n+1), i ≠ 0 ∧ S = SSet.horn n i))
    (w : (S : SSet) ⟶ twistedArrow X) (x : Δ[n] ⟶ X) (y : Δ[n] ⟶ X.op)
    (z : Δ[n] ⟶ twistedArrow Y)
    (hl : w ≫ twistedArrowSource X = S.ι ≫ x)
    (hr : w ≫ twistedArrowTarget X = S.ι ≫ y)
    (hw : w ≫ subdivide p = S.ι ≫ z)
    (hx : x ≫ p = z ≫ twistedArrowSource Y)
    (hy : y ≫ SSet.opFunctor.map p = z ≫ twistedArrowTarget Y) :
    ∃ a : Δ[n] ⟶ twistedArrow X, S.ι ≫ a = w ∧ a ≫ twistedArrowSource X = x ∧
      a ≫ twistedArrowTarget X = y ∧ a ≫ subdivide p = z := by
  let A := ofEnds w x y hl hr
  have lift : HasLiftingProperty (region A).ι p := by
    rcases hp with h | ⟨h,i,hi,rfl⟩
    · exact h _
    cases n with
    | zero => exact (hi (by omega)).elim
    | succ m =>
      rw [region_horn A]
      exact innerAnodyneExtensions_domain hi p h
  have sq := agrees A p z
    (by simpa only [SSet.yonedaEquiv_comp] using! congrArg SSet.yonedaEquiv hx)
    (by simpa only [SSet.yonedaEquiv_comp] using! congrArg opObjEquiv (congrArg SSet.yonedaEquiv hy)) hw
  obtain ⟨l⟩ := (lift.sq_hasLift sq).exists_lift
  let b := SSet.yonedaEquiv l.l
  have hit {d : SimplexCategory} {f : d ⟶ twistedArrowOrdinal.obj ⦋n⦌} {t : X.obj (op d)}
      (h : Piece A d f t) : X.map f.op b = t := by
    let s := (stdSimplex.objEquiv (m := op d) (n := twistedArrowOrdinal.obj ⦋n⦌)).symm f
    have hv : s ∈ (region A).obj (op d) := ⟨t, h⟩
    have u := ConcreteCategory.congr_hom (NatTrans.congr_app l.fac_left (op d)) ⟨s,hv⟩
    unfold b
    exact (restrict l.l f).symm.trans (u.trans (unique A (Classical.choose_spec
      (show ∃ v, Piece A d (stdSimplex.objEquiv s) v from hv)) h rfl))
  let a := (SSet.yonedaEquiv (X := twistedArrow X) (n := ⦋n⦌)).symm b
  have ha : SSet.yonedaEquiv a = b := Equiv.apply_symm_apply _ _
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · ext k v
    exact hit (full A (f := stdSimplex.objEquiv v.val) v.property)
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, ha]
    have e := hit (.src (𝟙 _))
    simp only [Category.id_comp, op_id, X.map_id, ConcreteCategory.id_apply] at e
    exact e
  · apply SSet.yonedaEquiv.injective
    apply SSet.opObjEquiv.injective
    rw [SSet.yonedaEquiv_comp, ha]
    have e := hit (.tgt (𝟙 _))
    simp only [Category.id_comp, op_id, X.map_id, ConcreteCategory.id_apply] at e
    exact e
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, ha]
    have e := congrArg SSet.yonedaEquiv l.fac_right
    rw [SSet.yonedaEquiv_comp] at e
    exact e.trans ((SSet.yonedaEquiv (X := Y) (n := twistedArrowOrdinal.obj ⦋n⦌)).apply_symm_apply _)

end Relative
end
end RSTT.TwistedTransfer
