import CubicalReflection.Comparison

/-! On right-extended objects the powers are the ordinary horizontal
interval powers of simplicial spaces. This gives a concrete comparison
for the arguments of the three tests. -/

open CategoryTheory Limits MonoidalCategory
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces
namespace TinyInterval.Derived
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def intervalIso : restrict.obj interval.{u} ≅ verticallyDiscrete.obj Δ[1] where
  hom := {
    app _ := { app := fun _ => ↾fun a => ⟨SimplexCategory.mkHom a.down⟩, naturality := fun _ _ _ => rfl }
    naturality _ _ _ := rfl }
  inv := {
    app _ := { app := fun _ => ↾fun a => ⟨a.down.toOrderHom⟩, naturality := fun _ _ _ => rfl }
    naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The actual argument of a pulled back test on an embedded parameter. -/
abbrev internalPower (n : ℕ) : Simplices.{u} ⥤ Simplices.{u} :=
  embed ⋙ Tiny.P n ⋙ restrict

def tensorN : ℕ → Cubes.{u} ⥤ Cubes.{u} := fun n => match n with
  | 0 => 𝟭 _
  | n+1 => tensorN n ⋙ tensorRight interval

def cylinderN : ℕ → Simplices.{u} ⥤ Simplices.{u} := fun n => match n with
  | 0 => 𝟭 _
  | n+1 => cylinderN n ⋙ tensorRight (verticallyDiscrete.obj Δ[1])

def expN : (n : ℕ) → tensorN.{u} n ⊣ Tiny.P n := fun n => match n with
  | 0 => Adjunction.id
  | n+1 => (expN n).comp cylinder

def commute : (n : ℕ) → tensorN.{u} n ⋙ restrict ≅ restrict ⋙ cylinderN n := fun n => match n with
  | 0 => Iso.refl _
  | n+1 => NatIso.ofComponents (fun X =>
      tensorIso ((commute n).app X) intervalIso) (by
      intro X Y f
      apply NatTrans.ext
      funext d
      apply NatTrans.ext
      funext e
      apply ConcreteCategory.hom_ext
      intro x
      exact Prod.ext
        (congrArg (fun a => (a.app d).app e x.1) ((commute n).hom.naturality f)) rfl)

def exchange (n : ℕ) : cylinderN.{u} n ⊣ internalPower n :=
  ((generated.comp (expN n)).comp inclusion).ofNatIsoLeft
    (Functor.isoWhiskerLeft generate (commute n) ≪≫
      Functor.isoWhiskerRight (asIso generated.{u}.unit).symm (cylinderN.{u} n))

namespace ReedyTest
variable {U X : Simplices.{u}} {n : ℕ} (D : ReedyTest (embed.obj U) n)

theorem embedded (b : X ⟶ U) : D.test.passes (embed.map b) ↔
    IsReedyTrivialFibration (pullback.snd D.display
      ((internalPower n).map b ≫ D.evaluate)) :=
  D.compare _

end ReedyTest
end
end TinyInterval.Derived
