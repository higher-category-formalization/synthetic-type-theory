import DirectedUniverse.Left
import DirectedUniverse.Vertical

/-!
# Fibrancy of the small left-fibration classifier

Over an exterior horn, extend a left fibration first as a Reedy fibration.
In the larger rectangle there is a vertical deformation to an extreme
vertex which belongs to the horn. Moving each lifting problem along this
deformation recovers the left condition on the entire extension.
-/
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension
universe u w
set_option backward.isDefEq.respectTransparency false

namespace V
open UniverseExtension.Vertical

def towardsZero {k n} (a : Arrow k n) (t : Arrow k 1) : Arrow k n where
  fn i := if t i = 0 then 0 else a i
  mono := by
    intro i j h
    by_cases z : t j = 0
    · have z' : t i = 0 := le_antisymm (z ▸ t.mono h) (Fin.zero_le _)
      simp [z,z']
    by_cases z' : t i = 0
    · simp [z']
    simpa [z,z'] using a.mono h

def towardsLast {k n} (a : Arrow k n) (t : Arrow k 1) : Arrow k n where
  fn i := if t i = 0 then a i else Fin.last n
  mono := by
    intro i j h
    by_cases z : t j = 0
    · have z' : t i = 0 := le_antisymm (z ▸ t.mono h) (Fin.zero_le _)
      simpa [z,z'] using a.mono h
    simp only [z,ite_false]
    exact Fin.le_last _

/-- A vertical homotopy to a map factoring through the smaller object.
The endpoint at the identity depends on the horn. -/
def contracts {A B : Double.{u}} (i : Hom A B) : Prop :=
  ∃ (t s : Fin 2) (H : Hom (prod B Vertical.interval) B) (f : Hom B A),
    H.comp (endpoint B t) = Hom.id B ∧ H.comp (endpoint B s) = i.comp f

theorem horn_contracts (m n : ℕ) (j : Fin (n+2)) : contracts (hornMap m n j) := by
  have nz : (0 : Fin (n+2)) ≠ Fin.last (n+1) := by simp
  by_cases h : (0 : Fin (n+2)) = j
  · let k : Hom (rectangle m (n+1)) (hornWall m n j) := ⟨fun z => ⟨(z.1,⟨fun _ => 0,fun _ => le_rfl⟩),
      .inr ⟨Fin.last (n+1),by rw [← h]; exact nz.symm,fun _ => nz⟩⟩,
      fun _ _ _ => rfl⟩
    exact ⟨1,0,⟨fun z => (z.1.1,towardsZero z.1.2 z.2),fun _ _ _ => rfl⟩,k,rfl,rfl⟩
  · let k : Hom (rectangle m (n+1)) (hornWall m n j) := ⟨fun z => ⟨(z.1,⟨fun _ => Fin.last (n+1),fun _ => le_rfl⟩),
      .inr ⟨0,h,fun _ => nz.symm⟩⟩,fun _ _ _ => rfl⟩
    exact ⟨0,1,⟨fun z => (z.1.1,towardsLast z.1.2 z.2),fun _ _ _ => rfl⟩,k,rfl,rfl⟩

theorem raised {A B : Double.{0}} {i : Hom A B} (h : contracts i) :
    contracts (grow.{u} i) := by
  obtain ⟨t,s,H,f,h₁,h₂⟩ := h
  refine ⟨t,s,(up B).hom.comp (H.comp (over (up B).inv Vertical.interval)),grow f,?_,?_⟩
  · exact Hom.ext fun z => congrArg ULift.up (Hom.at h₁ z.down)
  · exact Hom.ext fun z => congrArg ULift.up (Hom.at h₂ z.down)

theorem reflect {A B : Double.{u}} {P : Double.{w}} {Q : Double.{u}} {p : Hom P A} {q : Hom Q B}
    (F : Classification p q) (h : contracts F.name) (hq : Fib q)
    {X Y : Double.{0}} {i : Hom X Y} (hi : Inj i) (l : Lifts i p) : Lifts i q := by
  obtain ⟨t,s,H,f,ht,hs⟩ := h
  apply (lifts_iff _ _).mpr
  intro g
  let K := H.comp (over g Vertical.interval)
  have e : K.comp (endpoint Y t) = g := congrArg (fun a => Hom.comp a g) ht
  rw [← e]
  apply slide t hq hi s
  have k : K.comp (endpoint Y s) = F.name.comp (f.comp g) :=
    congrArg (fun a => Hom.comp a g) hs
  rw [k]
  apply (F.extendsOver _ _).mp
  exact (lifts_iff _ _).mp l _

theorem reflects_left {A B : Double.{u}} {P : Double.{w}} {Q : Double.{u}} {p : Hom P A} {q : Hom Q B}
    (F : Classification p q) (h : contracts F.name) (hq : Fib q)
    (hp : tests.Pass p) : tests.Pass q := by
  rintro (j|j)
  · exact (horns_iff _).mpr ((hornTest _).mpr hq) j
  · exact reflect F h hq (i := faceMap j.1 j.2) (fun _ _ _ _ e => Subtype.ext e)
      (hp (Sum.inr j))

end V

theorem extend_left (m n : ℕ) (j : Fin (n+2)) :
    CanExtend.{u} tests (hornMap m n j) := by
  intro X p hp
  obtain ⟨Q,q,hq,F,e⟩ := extend_horn (growComparison (hornMap m n j)) p
    ((hornTest _).mpr ((test_iff p).mp hp).1)
  have h : V.contracts F.name := e.symm ▸ V.raised (V.horn_contracts m n j)
  exact ⟨Q,q,V.reflects_left F h ((hornTest _).mp hq) hp,F,e⟩

theorem fibrant : IsReedyFibrant (obj Spaces.{u}) :=
  (Reedy.fibrant _).mpr (fun m n j => lift_codes (hornImage m n j) (extend_left m n j))

theorem internal :
    Nonempty (Classification (unique Spaces.{u}) (Tests.family.{u+1} horns)) :=
  (internal_iff tests).mpr ((code_fibrancy tests).mp ((Reedy.fibrant _).mp fibrant))

theorem generic_covariant :
    Nonempty (Parameter.Covariance.predicate fibrant.{u} generic_left.1).Value :=
  (Parameter.Covariance.left fibrant generic_left.1).mpr generic_left

end RSTT.Simplicial.DirectedUniverse
