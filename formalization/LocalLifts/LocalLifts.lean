import LocalLifts.Fixed

/-!
# Local and coherent choices

At a fixed edge the degree-zero condition suffices. For the universal
request a vertex represents a strictly natural cleavage.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open SSet HigherToposTheory
open LeanFormalizations.Quasicategories (sectionSpaceHomEquiv HasSimplicialHomotopyInverse)
open scoped Simplicial

noncomputable section
universe u

namespace RSTT.Grothendieck.Dual.LocalLifts

variable {X S T U : SSet.{u}} {p : X ⟶ S}

private def atPoint (r : Request p T) :
    { f : T ⊗ Δ[0] ⟶ E p // f ≫ project p = fst _ _ ≫ r.classify } ≃
    { f : T ⟶ E p // f ≫ project p = r.classify } := by
  let s := lift (𝟙 T) (stdSimplex.isTerminalObj₀.from T)
  have hs : s ≫ fst _ _ = 𝟙 _ := lift_fst _ _
  have ht : fst _ _ ≫ s = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, hs, Category.comp_id, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  exact {
    toFun := fun f ↦ ⟨s ≫ f.1, by rw [Category.assoc,f.2,← Category.assoc,hs,Category.id_comp]⟩
    invFun := fun f ↦ ⟨fst _ _ ≫ f.1, by rw [Category.assoc,f.2]⟩
    left_inv := fun f ↦ Subtype.ext (by
      change fst _ _ ≫ s ≫ f.1 = _
      rw [← Category.assoc,ht,Category.id_comp])
    right_inv := fun f ↦ Subtype.ext (by
      change s ≫ fst _ _ ≫ f.1 = _
      rw [← Category.assoc,hs,Category.id_comp]) }

def vertices (r : Request p T) : (space r) _⦋0⦌ ≃ Witness r :=
  SSet.yonedaEquiv.symm.trans ((sectionSpaceHomEquiv _ _ _).trans
    ((atPoint r).trans (comparison r)))

def Witness.restrict {r : Request p T} (w : Witness r) (k : U ⟶ T) :
    Witness (r.pre k) where
  hom := k ▷ Δ[1] ≫ w.hom
  over := by rw [Category.assoc,w.over]; rfl
  target := by rw [ι₁_comp_assoc,w.target]; rfl
  localEdges t := by
    rw [← Category.assoc,lift_whiskerRight,SSet.const_comp]
    exact w.localEdges _

/-- For a fixed base edge, existence at every specified vertex is
equivalent to existence of a coherent family. -/
theorem fixed_iff [InnerFibration p] (r : Request p T) (a : Δ[1] ⟶ S)
    (e : snd _ _ ≫ a = r.base) :
    Nonempty (Witness r) ↔ ∀ k : Δ[0] ⟶ T, Nonempty (Witness (r.pre k)) := by
  refine ⟨fun ⟨w⟩ k ↦ ⟨w.restrict k⟩, fun h ↦ ?_⟩
  obtain ⟨s,hs⟩ := exists_section_of_trivialKanFibrations (fixed_of_vertices r a e h)
  refine ⟨comparison r ⟨s ≫ pullback.fst _ _, ?_⟩⟩
  rw [Category.assoc,pullback.condition,← Category.assoc,hs,Category.id_comp]

/-- No existence assumption for a target other than those of r. -/
theorem fixed_contractible [InnerFibration p] (r : Request p T) (a : Δ[1] ⟶ S)
    (e : snd _ _ ≫ a = r.base) (w : Witness r) :
    (space r).KanComplex ∧ HasSimplicialHomotopyInverse (terminal.from (space r)) :=
  contractible r (fixed_of_vertices r a e (fun k ↦ ⟨w.restrict k⟩))

/-- For a single input, any vertex suffices to contract its space of lifts. -/
theorem point_contractible [InnerFibration p] (r : Request p Δ[0]) (x : (space r) _⦋0⦌) :
    (space r).KanComplex ∧ HasSimplicialHomotopyInverse (terminal.from (space r)) := by
  let i := lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u}))
  have e : snd _ _ ≫ i = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · unfold i; rw [Category.assoc,lift_snd,Category.comp_id,Category.id_comp]
  exact fixed_contractible r (i ≫ r.base) (by rw [← Category.assoc,e,Category.id_comp])
    (vertices r x)

abbrev choices (p : X ⟶ S) := space (Request.universal p)

private def chooseAll (w : Witness (Request.universal p)) : Cleavage p where
  liftFamily r := r.classify ▷ Δ[1] ≫ w.hom
  atTarget r := by rw [ι₁_comp_assoc,w.target,r.classify_target]
  over r := by rw [Category.assoc,w.over,r.classify_base]
  locality r := (w.restrict r.classify).localEdges
  natural r k := by rw [Request.classify_pre,comp_whiskerRight,Category.assoc]

private theorem cleavage_ext {c d : Cleavage p}
    (h : ∀ {T} (r : Request p T), c.liftFamily r = d.liftFamily r) : c = d := by
  cases c; cases d
  congr
  funext T r
  exact h r

def cleavages (p : X ⟶ S) : (choices p) _⦋0⦌ ≃ Cleavage p :=
  (vertices _).trans {
    toFun := chooseAll
    invFun := fun c ↦ ⟨c.liftFamily _,c.over _,c.atTarget _,c.locality _⟩
    left_inv := fun w ↦ Witness.ext (by
      change (Request.universal p).classify ▷ Δ[1] ≫ w.hom = _
      rw [classify_universal,id_whiskerRight,Category.id_comp])
    right_inv := fun c ↦ cleavage_ext (by
      intro T r
      change r.classify ▷ Δ[1] ≫ c.liftFamily (Request.universal p) = _
      rw [← c.natural]
      have h : (Request.universal p).pre r.classify = r :=
        classify_injective (by rw [Request.classify_pre,classify_universal,Category.comp_id])
      rw [h]) }

theorem choices_contractible (hp : IsCartesianFibration p) :
    (choices p).KanComplex ∧ HasSimplicialHomotopyInverse (terminal.from (choices p)) :=
  contractible _ (display_trivial hp _)

/-- A single strictly natural choice forces all higher choices to extend. -/
theorem choices_extend [InnerFibration p] (c : Cleavage p) (i : U ⟶ T) [Mono i]
    (f : U ⟶ choices p) : ∃ g : T ⟶ choices p, i ≫ g = f := by
  have h := selection_iff.2 (Nonempty.intro c)
  have hp : IsCartesianFibration p := (h.pointwise.isCartesianFibration_tfae.out 1 2).2 h.closed
  exact relative _ (display_trivial hp _) i f

end RSTT.Grothendieck.Dual.LocalLifts
