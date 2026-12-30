import HornLifts.Reindex

/-! # Action on actual spaces of dependent local lifts

A map need only preserve the distinguished edges. On a family of
dependent horn witnesses, the entire cylinder is postcomposed, with
the same parameter and indexing arrow in the base.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open SSet HigherToposTheory
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse opEdgeMap opEdgeMap_comp)
open scoped Simplicial

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts
open RSTT.Grothendieck.Dual

variable {B X Y T U K : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B}

def pushRequest {f : X ⟶ Y} (w : f ≫ q = p)
    (r : Request (opFunctor.map p) T) :
    Request (opFunctor.map q) T where
  base := r.base
  target := r.target ≫ opFunctor.map f
  endpoint := by rw [r.endpoint, Category.assoc, ← Functor.map_comp, w]

theorem push_pre {f : X ⟶ Y} (w : f ≫ q = p) (r : Request (opFunctor.map p) T) (k : U ⟶ T) :
    pushRequest w (r.pre k) = (pushRequest w r).pre k := by
  simp [pushRequest, Request.pre]

namespace MapOver

variable (f : MapOver p q) (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q)

include hp hq in
theorem carries (d : Δ[1] ⟶ X.op) (hd : Local (opFunctor.map p) d) :
    Local (opFunctor.map q) (d ≫ opFunctor.map f.hom) := by
  obtain ⟨e, rfl⟩ := op_surj d
  rw [← opEdgeMap_comp]
  exact (localEdge_iff hq _).mpr (f.preserves _ ((localEdge_iff hp _).mp hd))

def push (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q)
    {r : Request (opFunctor.map p) T} (s : Section r) :
    Section (pushRequest f.over r) where
  hom := s.hom ≫ opFunctor.map f.hom
  target := by rw [← Category.assoc, s.target]; rfl
  over := by rw [Category.assoc, ← Functor.map_comp, f.over, s.over]; rfl
  contracts t := by
    rw [← Category.assoc]
    exact carries f hp hq _ (s.contracts t)

theorem push_natural {r : Request (opFunctor.map p) T} (s : Section r) (k : U ⟶ T) :
    (f.push hp hq (s.pre k)).hom = ((f.push hp hq s).pre k).hom :=
  Category.assoc _ _ _

def action (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q)
    (r : Request (opFunctor.map p) T) :
    LocalLifts.space r ⟶ LocalLifts.space (pushRequest f.over r) := by
  have : InnerFibration (opFunctor.map p) := hp.1
  have : InnerFibration (opFunctor.map q) := hq.1
  let s := families r (LocalLifts.space r) (𝟙 _)
  refine (families _ _).symm ⟨s.hom ≫ opFunctor.map f.hom, ?_, ?_, ?_⟩
  · rw [Category.assoc, ← Functor.map_comp, f.over, s.over]
    rfl
  · rw [← Category.assoc, s.target]
    exact Category.assoc _ _ _
  · intro t
    rw [← Category.assoc]
    exact carries f hp hq _ (s.contracts t)

theorem action_eval (r : Request (opFunctor.map p) T) (s : K ⟶ LocalLifts.space r) :
    (LocalLifts.families _ _ (s ≫ f.action hp hq r)).hom =
      (LocalLifts.families _ _ s).hom ≫ opFunctor.map f.hom := by
  have : InnerFibration (opFunctor.map p) := hp.1
  have : InnerFibration (opFunctor.map q) := hq.1
  change (families _ _ (s ≫ f.action hp hq r)).hom = (families _ _ s).hom ≫ _
  rw [families_pre]
  unfold action
  rw [Equiv.apply_symm_apply]
  change (T ◁ s) ▷ Δ[1] ≫ ((families r (LocalLifts.space r) (𝟙 _)).hom ≫ _) = _
  rw [← Category.assoc, ← families_pre, Category.comp_id]

theorem action_equivalence (r : Request (opFunctor.map p) T) :
    HasSimplicialHomotopyInverse (f.action hp hq r) := by
  obtain ⟨h, hc⟩ := LocalLifts.contractible r (LocalLifts.display_trivial hp r)
  obtain ⟨h', hc'⟩ := LocalLifts.contractible (pushRequest f.over r)
    (LocalLifts.display_trivial hq _)
  exact maps_of_contractible _ hc hc'

end MapOver

/-- The property of carrying horn sections can itself detect maps.
Testing point contexts in the reverse direction suffices. -/
theorem preserves_iff (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q)
    {f : X ⟶ Y} (w : f ≫ q = p) :
    (∀ e : Δ[1] ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ f)) ↔
    ∀ {T : SSet.{u}} (r : Request (opFunctor.map p) T) (s : Section r),
      ∃ t : Section (pushRequest w r), t.hom = s.hom ≫ opFunctor.map f := by
  constructor
  · exact fun h _ _ s => ⟨MapOver.push ⟨f,w,h⟩ hp hq s, rfl⟩
  intro h e he
  let d := snd (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫ opEdgeMap e
  let r : Request (opFunctor.map p) Δ[0] :=
    ⟨d ≫ opFunctor.map p, ι₁ ≫ d, (Category.assoc _ _ _).symm⟩
  have hd : ∀ t : (Δ[0] : SSet.{u}) _⦋0⦌,
      lift (SSet.const t) (𝟙 _) ≫ d = opEdgeMap e := by
    intro t
    unfold d
    rw [← Category.assoc, lift_snd, Category.id_comp]
  let s : Section r := ⟨d, rfl, rfl, fun t => by
    rw [hd]
    exact (localEdge_iff hp _).mpr he⟩
  obtain ⟨t, ht⟩ := h r s
  have ht' := t.contracts (stdSimplex.obj₀Equiv.symm 0)
  rw [ht, ← Category.assoc] at ht'
  dsimp only [s] at ht'
  rw [hd, ← opEdgeMap_comp] at ht'
  exact (localEdge_iff hq _).mp ht'

end RSTT.Grothendieck.HornLifts
