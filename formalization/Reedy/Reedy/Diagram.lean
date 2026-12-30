import Simplicial.Lifts
import LeanFormalizations.CompleteSegalSpaces.ReedyExternalProductLifting

/-!
# The two presentations of bisimplicial sets

The first index is horizontal. Work uncurried for the comparison of
squares, so that naturality in both parameters is a single equation.
-/
open CategoryTheory Opposite
open scoped Simplicial CategoryTheory.Prod
open LeanFormalizations.CompleteSegalSpaces

namespace RSTT.Simplicial.Transfer.Reedy
open Double
universe u

abbrev Grid := SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ
abbrev Diagram := Grid ⥤ Type u

def read {m n : SimplexCategory} (a : m ⟶ n) : Transfer.Arrow m.len n.len :=
  ⟨a.toOrderHom, fun h => a.toOrderHom.monotone h⟩

def write {m n : ℕ} (a : Transfer.Arrow m n) : ⦋m⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom ⟨a.fn, fun _ _ => a.mono⟩

def diagram (X : Double.{u}) : Diagram.{u} where
  obj j := X.level j.1.unop.len j.2.unop.len
  map f := TypeCat.ofHom (X.pull (read f.1.unop) (read f.2.unop))
  map_id _ := by ext z; exact X.id z
  map_comp f g := by ext z; exact (X.comp (read f.1.unop) (read f.2.unop) (read g.1.unop) (read g.2.unop) z).symm

def forget (X : Diagram.{u}) : Double.{u} where
  level m n := X.obj (op ⦋m⦌, op ⦋n⦌)
  pull a b z := X.map ((write a).op ×ₘ (write b).op) z
  id z := ConcreteCategory.congr_hom (X.map_id _) z
  comp a b c d z := ConcreteCategory.congr_hom (X.map_comp
    ((write a).op ×ₘ (write b).op) ((write c).op ×ₘ (write d).op)).symm z

variable {A B X Y : Double.{u}}

def nat (p : Hom X Y) : diagram X ⟶ diagram Y where
  app _ := TypeCat.ofHom p.app
  naturality _ _ f := by ext z; exact p.nat (read f.1.unop) (read f.2.unop) z

def raw {F G : Diagram.{u}} (p : F ⟶ G) : Hom (forget F) (forget G) where
  app {m n} z := p.app (op ⦋m⦌, op ⦋n⦌) z
  nat a b z := ConcreteCategory.congr_hom (p.naturality ((write a).op ×ₘ (write b).op)) z

theorem roundTrip (X : Double) : forget (diagram X) = X := rfl
def presentation (F : Diagram.{u}) : diagram (forget F) ≅ F :=
  NatIso.ofComponents (fun _ => CategoryTheory.Iso.refl _) (by
    intro i j f
    ext x
    have h : ((write (read f.1.unop)).op ×ₘ (write (read f.2.unop)).op) = f := by
      apply Prod.ext <;> apply Quiver.Hom.unop_inj <;> apply SimplexCategory.Hom.ext' <;> ext <;> rfl
    exact congrArg (fun g : i ⟶ j => F.map g x) h)

def out {F : Diagram.{u}} (p : Hom (forget F) X) : F ⟶ diagram X :=
  (presentation F).inv ≫ nat p

def obj (X : Double.{u}) : BisimplicialSet.{u} := Functor.curry.obj (diagram X)
def map (p : Hom X Y) : obj X ⟶ obj Y := Functor.curry.map (nat p)

theorem lifts {D E : Diagram.{u}} (b : D ⟶ E) (p : Hom X Y) :
    Lifts (raw b) p ↔ HasLiftingProperty b (nat p) := by
  constructor
  · intro h
    refine ⟨fun {f g} sq => ?_⟩
    obtain ⟨l, s, t⟩ := h (raw f) (raw g) (congrArg raw sq.w)
    refine ⟨⟨⟨out l, ?_, ?_⟩⟩⟩
    · ext j z; exact Hom.at s (m := j.1.unop.len) (n := j.2.unop.len) z
    · ext j z; exact Hom.at t (m := j.1.unop.len) (n := j.2.unop.len) z
  · intro h f g e
    have sq : CommSq (out f) b (nat p) (out g) := ⟨by
      ext j z; exact Hom.at e (m := j.1.unop.len) (n := j.2.unop.len) z⟩
    exact ⟨raw sq.lift, congrArg raw sq.fac_left, congrArg raw sq.fac_right⟩

theorem fibration (p : Hom X Y) :
    IsReedyFibration (map p) ↔
      ∀ ⦃U V : BisimplicialSet.{u}⦄ (b : U ⟶ V), reedyGeneratingTrivialCofibrations b →
        Lifts (raw (Functor.uncurry.map b)) p := by
  rw [isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp]
  have t {U V : BisimplicialSet.{u}} (b : U ⟶ V) :
      Lifts (raw (Functor.uncurry.map b)) p ↔ HasLiftingProperty b (map p) := by
    rw [lifts, ← Functor.hasLiftingProperty_iff_of_isEquivalence Functor.currying.inverse]
    let e : BisimplicialSet.{u} ≌ Diagram.{u} := Functor.currying
    exact HasLiftingProperty.iff_of_arrow_iso_left (CategoryTheory.Arrow.isoMk
      (e.unitIso.app U) (e.unitIso.app V) (e.unitIso.hom.naturality b)).symm (map p)
  exact ⟨fun h _ _ b hb => (t b).mpr (h b hb), fun h _ _ b hb => (t b).mp (h b hb)⟩

end RSTT.Simplicial.Transfer.Reedy
