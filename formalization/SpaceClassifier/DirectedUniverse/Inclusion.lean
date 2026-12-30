import DirectedUniverse.Fibrant
import UniverseExtension.CodedJ

/-!
# Keeping the chosen name of an external family

The inclusion of left codes into all small Reedy codes is both a
monomorphism and a Reedy fibration. The strict lifting square remembers
a prescribed name exactly.
-/
open CategoryTheory
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension
universe u v
set_option backward.isDefEq.respectTransparency false

def embed : Hom Spaces.{u} Codes.U.{u} where
  app x := ⟨x.val, fun j => x.property (Sum.inl j)⟩
  nat _ _ _ := rfl

theorem cancel {A : Double.{v}} {a b : Hom A Spaces.{u}}
    (h : embed.comp a = embed.comp b) : a = b :=
  Hom.ext fun z => Subtype.ext (congrArg (fun v : Codes.U.{u}.level _ _ => v.val) (Hom.at h z))

theorem embed_mono : Mono (map embed.{u}) := by
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro m
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro n
  apply (mono_iff_injective _).mpr
  intro x y h
  exact Subtype.ext (congrArg (fun v : Codes.U.{u}.level _ _ => v.val) h)

/-- Classification of the pointed family by the underlying Reedy universe.
Its chosen name is exactly the inclusion. -/
def inclusionSquare : Classification pointed.{u} Codes.d :=
  (pullback generic tests.inclusion).factor horns.inclusion embed rfl

variable {X : Double.{v}}

/-- An entire diagram of small types is classified by the space codes
precisely if its decoded family is left. -/
theorem factors (a : Hom X Codes.U.{u}) :
    tests.Pass (Sec.drop generic (horns.inclusion.comp a)) ↔
      ∃ b : Hom X Spaces.{u}, embed.comp b = a := by
  let G := pullback generic (horns.inclusion.comp a)
  constructor
  · intro h
    exact ⟨⟨fun x => ⟨(a.app x).val,tests.good_name G h x⟩,
      fun i j x => Subtype.ext (congrArg (fun v : Codes.U.{u}.level _ _ => v.val) (a.nat i j x))⟩,rfl⟩
  · rintro ⟨b,rfl⟩
    exact tests.pull ((pullback generic (tests.inclusion.comp b)).factor
      tests.inclusion b rfl) tests.generic_pass

theorem embed_lift {A B : Double.{u+1}} (i : Hom A B) (h : V.contracts i) :
    Lifts i embed.{u} := by
  intro a b e
  let G := pullback generic (horns.inclusion.comp b)
  let F := pullback generic (horns.inclusion.comp (b.comp i))
  have hq : Fib (Sec.drop generic (horns.inclusion.comp b)) :=
    (hornTest _).mp ((horns_iff _).mp
      (horns.pull (G.factor horns.inclusion b rfl) horns.generic_pass))
  have hp := (factors (b.comp i)).mpr ⟨a,e⟩
  have hh := V.reflects_left (F.factor (horns.inclusion.comp b) i rfl) h hq hp
  obtain ⟨z,hz⟩ := (factors b).mp hh
  exact ⟨z,cancel ((congrArg (fun x => Hom.comp x i) hz).trans e.symm),hz⟩

theorem embed_fib : Fib embed.{u} := by
  apply (hornTest _).mp
  intro m n j
  apply changeSource (growComparison.{u+1} (hornMap m n j)).symm
  exact embed_lift _ (V.raised (V.horn_contracts m n j))

end RSTT.Simplicial.DirectedUniverse
