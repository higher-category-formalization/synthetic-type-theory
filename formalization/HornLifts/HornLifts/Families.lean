import HornLifts.Reflexive

/-! # The family of dependent lifting problems

The opposite convention fixes a target. A choice keeps the entire base
cylinder and target map fixed and supplies local horn contractions at
each vertex. Parameterized choices are represented by the same section
space as the HTT lifting test.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open SSet HigherToposTheory
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse opEdgeMap)
open scoped Simplicial

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts
open RSTT.Grothendieck.Dual

variable {X S T U K : SSet.{u}} {p : X ⟶ S}

/-- A dependent edge over a specified base arrow, in an arbitrary context. -/
@[ext] structure Section (r : Request p T) where
  hom : T ⊗ Δ[1] ⟶ X
  over : hom ≫ p = r.base
  target : ι₁ ≫ hom = r.target
  contracts : ∀ t : T _⦋0⦌, Local p (lift (SSet.const t) (𝟙 _) ≫ hom)

/-- Reindex all input data while retaining the displayed section. -/
def Section.pre {r : Request p T} (s : Section r) (k : U ⟶ T) : Section (r.pre k) where
  hom := k ▷ Δ[1] ≫ s.hom
  over := by rw [Category.assoc,s.over]; rfl
  target := by rw [ι₁_comp_assoc,s.target]; rfl
  contracts t := by
    rw [← Category.assoc,lift_whiskerRight,SSet.const_comp]
    exact s.contracts _

/-- The strict presheaf of dependent sections, with a path at the horn
vertex, agrees with the presheaf of geometric witnesses. -/
def comparison [InnerFibration p] (r : Request p T) : Section r ≃ LocalLifts.Witness r where
  toFun s := ⟨s.hom, s.over, s.target, fun t => (local_iff p _).mp (s.contracts t)⟩
  invFun w := ⟨w.hom, w.over, w.target, fun t => (local_iff p _).mpr (w.localEdges t)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem comparison_pre [InnerFibration p] {r : Request p T} (s : Section r) (k : U ⟶ T) :
    comparison (r.pre k) (s.pre k) = (comparison r s).restrict k := rfl

def families [InnerFibration p] (r : Request p T) (K : SSet.{u}) :
    (K ⟶ LocalLifts.space r) ≃ Section (r.pre (fst T K)) :=
  (LocalLifts.families r K).trans (comparison _).symm

theorem families_pre [InnerFibration p] (r : Request p T) (s : K ⟶ LocalLifts.space r)
    (k : U ⟶ K) :
    (families r U (k ≫ s)).hom = (T ◁ k) ▷ Δ[1] ≫ (families r K s).hom :=
  LocalLifts.families_pre _ _ _

def vertices [InnerFibration p] (r : Request p T) :
    (LocalLifts.space r) _⦋0⦌ ≃ Section r :=
  (LocalLifts.vertices r).trans (comparison _).symm

theorem fixed_iff [InnerFibration p] (r : Request p T) (a : Δ[1] ⟶ S)
    (e : snd _ _ ≫ a = r.base) :
    Nonempty (Section r) ↔ ∀ k : Δ[0] ⟶ T, Nonempty (Section (r.pre k)) :=
  (comparison r).nonempty_congr.trans ((LocalLifts.fixed_iff r a e).trans
    (forall_congr' (fun _ => (comparison _).nonempty_congr.symm)))

theorem point_contractible [InnerFibration p] (r : Request p Δ[0]) (s : Section r) :
    (LocalLifts.space r).KanComplex ∧
    HasSimplicialHomotopyInverse (terminal.from (LocalLifts.space r)) :=
  LocalLifts.point_contractible r ((vertices r).symm s)

/-- The dependent product, with its strict substitution law. -/
structure Choices (p : X ⟶ S) where
  choose : ∀ {T : SSet.{u}} (r : Request p T), Section r
  natural : ∀ {T U} (r : Request p T) (k : U ⟶ T), choose (r.pre k) = (choose r).pre k

def cleavages [InnerFibration p] : Choices p ≃ Cleavage p where
  toFun c := {
    liftFamily := fun r => (c.choose r).hom
    atTarget := fun r => (c.choose r).target
    over := fun r => (c.choose r).over
    locality := fun r => (comparison r (c.choose r)).localEdges
    natural := fun r k => congrArg Section.hom (c.natural r k) }
  invFun c := {
    choose := fun r => ⟨c.liftFamily r, c.over r, c.atTarget r,
      fun t => (local_iff _ _).mpr (c.locality r t)⟩
    natural := fun r k => Section.ext (c.natural r k) }
  left_inv _ := rfl
  right_inv _ := rfl

def choices [InnerFibration p] : (LocalLifts.choices p) _⦋0⦌ ≃ Choices p :=
  (LocalLifts.cleavages p).trans cleavages.symm

theorem selection_iff [InnerFibration p] :
    Nonempty (Choices p) ↔ Dual.Selection p :=
  cleavages.nonempty_congr.trans Dual.selection_iff.symm

/-- A single choice contracts the entire space. The assessment is in
simplicial sets, so this includes extension of families along all monos. -/
theorem choices_trivial [InnerFibration p] (c : Choices p) :
    trivialKanFibrations (terminal.from (LocalLifts.choices p)) := by
  have h := selection_iff.mp ⟨c⟩
  have hp : IsCartesianFibration p := (h.pointwise.isCartesianFibration_tfae.out 1 2).2 h.closed
  exact LocalLifts.space_trivial _ (LocalLifts.display_trivial hp _)

/-- Give the path test in the original cocartesian orientation. -/
def LocalEdge (p : X ⟶ S) (e : Δ[1] ⟶ X) : Prop :=
  Local (opFunctor.map p) (opEdgeMap e)

abbrev Coherent (p : X ⟶ S) := Choices (opFunctor.map p)

theorem coherent_iff [InnerFibration p] :
    Nonempty (Coherent p) ↔ IsCocartesianFibration p := by
  have := oppositeInner p
  exact selection_iff.trans RSTT.Grothendieck.coherent_iff

theorem global [InnerFibration p] (c : Coherent p) {e : Δ[1] ⟶ X}
    (he : LocalEdge p e) : IsCocartesianEdge p e := by
  have := oppositeInner p
  exact RSTT.Grothendieck.Coherent.global (selection_iff.mp ⟨c⟩)
    ((local_iff _ _).mp he)

/-- Recover the separate composition condition from the preprint. -/
theorem closed [InnerFibration p] (c : Coherent p) : Closed p := by
  have := oppositeInner p
  exact RSTT.Grothendieck.Coherent.closed (selection_iff.mp ⟨c⟩)

end RSTT.Grothendieck.HornLifts
