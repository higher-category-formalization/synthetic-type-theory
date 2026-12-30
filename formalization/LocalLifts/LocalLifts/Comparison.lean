import Cocartesian.Uniform
import HigherToposTheory.Chapter1.FullSubcategory

/-!
# The space of local lifts over a request

Use the Cartesian convention of `Dual.Request`. A point in the arrow
object is required to be locally Cartesian. A simplex supplies the
whole family in the arrow object, with this test at all its vertices.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open Opposite SSet HigherToposTheory
open scoped Simplicial

noncomputable section
universe u

namespace RSTT.Grothendieck.Dual.LocalLifts

variable {X S T U : SSet.{u}} {p : X ⟶ S}

def atVertex (v : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) : Δ[1] ⟶ X :=
  lift (𝟙 _) (SSet.const v) ≫ uncurry (𝟙 _)

def test (p : X ⟶ S) : ObjectProperty ((ihom (Δ[1] : SSet.{u})).obj X).HomotopyCategory :=
  fun v ↦ IsLocallyCartesianEdge p (atVertex (HomotopyCategory.objEquiv v))

abbrev edges (p : X ⟶ S) := fullSubcategory _ (test p)
abbrev E (p : X ⟶ S) : SSet.{u} := edges p

private def swap (T U : SSet.{u}) : T ⊗ U ⟶ U ⊗ T := lift (snd _ _) (fst _ _)

private theorem twice (T U : SSet.{u}) : swap T U ≫ swap U T = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [swap]

def family (f : T ⟶ E p) : T ⊗ Δ[1] ⟶ X :=
  swap _ _ ≫ uncurry (f ≫ (edges p).ι)

theorem family_pre (f : T ⟶ E p) (k : U ⟶ T) :
    family (k ≫ f) = k ▷ Δ[1] ≫ family f := by
  have h : swap U Δ[1] ≫ Δ[1] ◁ k = k ▷ Δ[1] ≫ swap T Δ[1] := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [swap]
  rw [family, family, Category.assoc, uncurry_natural_left, ← Category.assoc, h, Category.assoc]

theorem family_injective : Function.Injective (family (T := T) (p := p)) := by
  intro f g h
  apply (cancel_mono (edges p).ι).1
  apply uncurry_injective
  simpa only [family, ← Category.assoc, twice, Category.id_comp] using
    congrArg (swap Δ[1] T ≫ ·) h

private theorem vertex (f : T ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (t : T _⦋0⦌) :
    atVertex (f.app (op ⦋0⦌) t) =
      lift (SSet.const t) (𝟙 _) ≫ swap T Δ[1] ≫ uncurry f := by
  have e : lift (SSet.const t) (𝟙 _) ≫ swap T Δ[1] ≫ Δ[1] ◁ f =
      lift (𝟙 _) (SSet.const (f.app (op ⦋0⦌) t)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [swap, SSet.const_comp]
  rw [atVertex, ← e, Category.assoc, Category.assoc, ← uncurry_natural_left, Category.comp_id]

def LocalFamily (p : X ⟶ S) (l : T ⊗ Δ[1] ⟶ X) : Prop :=
  ∀ t : T _⦋0⦌, IsLocallyCartesianEdge p (lift (SSet.const t) (𝟙 _) ≫ l)

theorem locality (f : T ⟶ E p) : LocalFamily p (family f) := by
  intro t
  rw [family, ← vertex]
  exact (mem_fullSubcategory_obj_zero (test p) _).1 (f.app _ t).2

def name (l : T ⊗ Δ[1] ⟶ X) (h : LocalFamily p l) : T ⟶ E p :=
  Subcomplex.lift (curry (swap _ _ ≫ l)) (by
    apply range_le_fullSubcategory_of_vertices
    intro t
    change IsLocallyCartesianEdge p (atVertex ((curry (swap Δ[1] T ≫ l)).app _ t))
    rw [vertex, uncurry_curry, ← Category.assoc (swap _ _), twice, Category.id_comp]
    exact h t)

theorem family_name (l : T ⊗ Δ[1] ⟶ X) (h : LocalFamily p l) : family (name l h) = l := by
  rw [family, name, Subcomplex.lift_ι, uncurry_curry, ← Category.assoc, twice, Category.id_comp]

/-- The data retained when forgetting a lift. -/
def request (p : X ⟶ S) (l : T ⊗ Δ[1] ⟶ X) : Request p T :=
  ⟨l ≫ p, ι₁ ≫ l, (Category.assoc _ _ _).symm⟩

private theorem request_ext {r s : Request p T}
    (b : r.base = s.base) (t : r.target = s.target) : r = s := by
  cases r; cases s; congr

theorem classify_injective : Function.Injective (Request.classify (T := T) (p := p)) := by
  intro r s e
  apply request_ext
  · rw [← r.classify_base, ← s.classify_base, e]
  · rw [← r.classify_target, ← s.classify_target, e]

theorem classify_universal (p : X ⟶ S) :
    (Request.universal p).classify = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Request.classify, pullback.lift_fst, Category.id_comp]
    change curry (swap _ _ ≫ swap _ _ ≫ uncurry (pullback.fst (evalAtVertex (pt 1) S) p)) = _
    rw [← Category.assoc, twice, Category.id_comp, curry_uncurry]
  · rw [Request.classify, pullback.lift_snd, Category.id_comp]; rfl

def project (p : X ⟶ S) : E p ⟶ Request.all p :=
  (request p (family (𝟙 (E p)))).classify

theorem project_family (f : T ⟶ E p) :
    f ≫ project p = (request p (family f)).classify := by
  rw [project, ← Request.classify_pre]
  rfl

/-- A lift of an input family is a cylinder, including both strict
equations and the local tests of the edges over its vertices. -/
@[ext] structure Witness (r : Request p T) where
  hom : T ⊗ Δ[1] ⟶ X
  over : hom ≫ p = r.base
  target : ι₁ ≫ hom = r.target
  localEdges : LocalFamily p hom

theorem over_iff (f : T ⟶ E p) (r : Request p T) :
    f ≫ project p = r.classify ↔
      family f ≫ p = r.base ∧ ι₁ ≫ family f = r.target := by
  rw [project_family, classify_injective.eq_iff]
  exact ⟨fun e ↦ ⟨congrArg Request.base e, congrArg Request.target e⟩,
    fun ⟨b,t⟩ ↦ request_ext b t⟩

def comparison (r : Request p T) :
    { f : T ⟶ E p // f ≫ project p = r.classify } ≃ Witness r where
  toFun f := ⟨family f.1, ((over_iff _ _).1 f.2).1, ((over_iff _ _).1 f.2).2, locality _⟩
  invFun w := ⟨name w.hom w.localEdges, (over_iff _ _).2 (by
    rw [family_name]; exact ⟨w.over,w.target⟩)⟩
  left_inv f := Subtype.ext (family_injective (family_name _ (locality f.1)))
  right_inv w := Witness.ext (family_name _ w.localEdges)

theorem selection_iff_section :
    Selection p ↔ ∃ s : Request.all p ⟶ E p, s ≫ project p = 𝟙 _ := by
  constructor
  · intro h
    let r := Request.universal p
    obtain ⟨l, t, b, e⟩ := h _ r.base r.target r.endpoint
    let s := (comparison r).symm ⟨l,b,t,e⟩
    exact ⟨s.1, s.2.trans (classify_universal p)⟩
  · rintro ⟨s, hs⟩ T b y e
    let r : Request p T := ⟨b,y,e⟩
    let w := comparison r ⟨r.classify ≫ s, by rw [Category.assoc, hs, Category.comp_id]⟩
    exact ⟨w.hom,w.target,w.over,w.localEdges⟩

end RSTT.Grothendieck.Dual.LocalLifts
