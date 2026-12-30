import UniverseExtension.Reedy
import UniverseExtension.Small

/-! Fibrancy of codes for small Reedy fibrations, at every universe level. -/
open CategoryTheory HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.UniverseExtension
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe
universe u v

theorem canExtend_horn (m n : ℕ) (j : Fin (n+2)) :
    CanExtend.{u} horns (hornMap m n j) := by
  intro X p hp
  obtain ⟨D,q,hq,F⟩ := extend_horn (growComparison (hornMap m n j)) p ((horns_iff _).mp hp)
  exact ⟨D,q,(horns_iff _).mpr hq,F⟩

/-- The total space of the extension fits in the universe of the fibers,
even when the input presentation has a larger total space. -/
theorem small_horn (m n : ℕ) (j : Fin (n+2)) {P : Double.{v}}
    (p : Hom P (hornWall m n j)) (S : Presentation.{u} p) (hp : HornTest p) :
    ∃ (D : Double.{u}) (q : Hom D (rectangle m (n+1))),
      HornTest q ∧ ∃ F : Classification p q, F.name = hornMap m n j := by
  obtain ⟨D,q,hq,F⟩ := shrink_extend (canExtend_horn m n j) p S ((horns_iff _).mpr hp)
  exact ⟨D,q,(horns_iff _).mp hq,F⟩

theorem code_lifts : HornTest (unique (Tests.codes.{u} horns)) :=
  fun m n j => lift_codes (hornImage m n j) (canExtend_horn m n j)

theorem extensions (m n : ℕ) (j : Fin (n+2)) :
    Tests.ExtendsAll.{u} horns (hornMap m n j) :=
  ((code_fibrancy horns).mp code_lifts) m n j

theorem fibrant_codes : IsReedyFibrant (obj (Tests.codes.{u} horns)) :=
  codes_fibrant.mpr extensions

theorem codes_as_type :
    Nonempty (Classification (unique (Tests.codes.{u} horns)) (Tests.family.{u+1} horns)) :=
  classify_codes.mpr fibrant_codes

end RSTT.Simplicial.UniverseExtension
