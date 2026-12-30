import DirectedUniverse.Inclusion
import CovariantTransfer.Context

/-! Classification with a fixed ordinary name. No replacement or
fibrancy assumption on parameter objects is used in the geometric test. -/

open CategoryTheory Opposite
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial
namespace RSTT.Simplicial.SpaceFamilies
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension DirectedUniverse Split.Parameter

universe u
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000


variable {X T : Double.{u+1}}

/-- Decode the ordinary code using the original slots of the universe. -/
abbrev projection (a : Hom X Codes.U.{u}) :=
  Sec.drop generic.{u} (horns.inclusion.comp a)

theorem projection_fib (a : Hom X Codes.U.{u}) : Fib (projection a) :=
  (hornTest _).mp ((horns_iff _).mp
    (horns.pull ((pullback generic (horns.inclusion.comp a)).factor horns.inclusion a rfl)
      horns.generic_pass))

theorem factor_iff (a : Hom X Codes.U.{u}) :
    (∃ b : Hom X Spaces.{u}, embed.comp b = a) ↔ IsReedyLeftFibration (map (projection a)) :=
  (factors a).symm.trans (test_iff _)

def input (h : IsReedyFibrant (obj X)) (a : Hom X Codes.U.{u}) : External.Input.{u+1} :=
  ⟨X, _, h, projection a, projection_fib a⟩

/-- Here covariance is the open interpretation of the ordinary §8
predicate, including the context of a line and a point over its source. -/
theorem factor_syntax (h : IsReedyFibrant (obj X)) (a : Hom X Codes.U.{u}) :
    (∃ b : Hom X Spaces.{u}, embed.comp b = a) ↔ Nonempty (input h a).cov.Value :=
  (factor_iff a).trans (input h a).left.symm

/-- Every probe names a varying family on X. -/
abbrev diagrams (X : Double.{u+1}) := Double.power X Spaces.{u}
abbrev names (X : Double.{u+1}) := Double.power X Codes.U.{u}

def includeNames (X : Double.{u+1}) : Hom (diagrams X) (names X) :=
  curry (embed.comp (uncurry (.id _)))

theorem include_uncurry (a : Hom T (diagrams X)) :
    uncurry ((includeNames X).comp a) = embed.comp (uncurry a) := by
  rw [uncurry_pre,includeNames,uncurry_curry]
  rfl

theorem include_cancel {a b : Hom T (diagrams X)}
    (e : (includeNames X).comp a = (includeNames X).comp b) : a = b := by
  have h := congrArg uncurry e
  rw [include_uncurry, include_uncurry] at h
  have p := DirectedUniverse.cancel h
  rw [← curry_uncurry a, p, curry_uncurry]

/-- A comparison on the whole product. Horizontally variable T are
allowed here since the left-lifting test also varies in T. -/
theorem factor_probe (f : Hom T (names X)) :
    (∃ b : Hom T (diagrams X), (includeNames X).comp b = f) ↔
      IsReedyLeftFibration (map (projection (uncurry f))) := by
  rw [← factor_iff]
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨uncurry b, (include_uncurry b).symm⟩
  · rintro ⟨b,h⟩
    refine ⟨curry b, ?_⟩
    have e : uncurry ((includeNames X).comp (curry b)) = uncurry f := by
      rw [include_uncurry, uncurry_curry, h]
    exact (curry_uncurry _).symm.trans ((congrArg curry e).trans (curry_uncurry _))

end
end RSTT.Simplicial.SpaceFamilies
