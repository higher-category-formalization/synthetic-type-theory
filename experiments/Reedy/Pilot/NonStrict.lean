import Reedy.Left
import UniverseBridge
import Lifts.Lifting

/-! The codiscrete bisimplicial set on two vertices has extensions along
every mono. A specified start still allows two different endpoints. -/
namespace RSTT.Simplicial.Transfer.Reedy
open Double Geometric Families Families.Covariant
open LeanFormalizations.CompleteSegalSpaces

theorem directed {X Y : Double} (p : Hom X Y)
    (hp : IsReedyFibration (map p)) :
    Wall p ↔ IsReedyLeftFibration (map p) :=
  (wall_display p).trans (a27 p hp)

namespace NonStrict

def colours : Double where
  level m n := Fin (m+1) → Fin (n+1) → Bool
  pull a b x i j := x (a i) (b j)
  id _ := rfl
  comp _ _ _ _ _ := rfl

abbrev p := Families.unique colours

def paint {X : Double} (f : X.level 0 0 → Bool) : Hom X colours where
  app x i j := f (X.pull (.vertex i) (.vertex j) x)
  nat a b z := by
    funext i j
    exact congrArg f (X.comp a b (.vertex i) (.vertex j) z)

theorem extend {X Y : Double} (i : Hom X Y)
    (hi : Function.Injective (i.app (m := 0) (n := 0))) : Lifts i p := by
  intro f g _
  let a (x : X.level 0 0) := f.app x 0 0
  let k := Function.extend (i.app (m := 0) (n := 0)) a (fun _ => false)
  refine ⟨paint k, Hom.ext ?_, terminal _ _⟩
  intro m n z
  funext r s
  change k (Y.pull (.vertex r) (.vertex s) (i.app z)) = f.app z r s
  rw [← i.nat]
  unfold k
  rw [Function.Injective.extend_apply hi]
  exact congrArg (fun v => v 0 0) (f.nat (.vertex r) (.vertex s) z)

theorem fib : IsReedyFibration (map p) := by
  apply (hornTest p).mp
  intro m n j
  exact extend _ (fun _ _ h => Subtype.ext h)

theorem left : IsReedyLeftFibration (map p) := by
  refine ⟨fib, ?_⟩
  have h : IsReedyTrivialFibration (map p) :=
    (rectangleTest _).mp (fun _ _ => extend _ (fun _ _ h => Subtype.ext h))
  intro n
  have : CategoryTheory.Mono (horizontalInitialVertex.{0} n) := by
    refine ⟨?_⟩
    intro Z f g _
    apply SSet.hom_ext; rintro ⟨⟨m⟩⟩
    apply CategoryTheory.ConcreteCategory.hom_ext; intro z; apply SSet.stdSimplex.ext; intro k
    exact (show ∀ i j : Fin 1, i = j by decide) _ _
  exact (isReedyTrivialFibration_iff_relativeHorizontalRestriction_mono (map p)).mp h _

def line (b : Bool) : (Double.power intervalObject colours).level 0 0 :=
  paint (fun z => if (show Transfer.Arrow 0 1 from z.2) 0 = 0 then false else b)

theorem not_strict : ¬ Nonempty (Strict p) := by
  rintro ⟨s⟩
  have same : (a29 p).app (line false) = (a29 p).app (line true) := by
    apply Subtype.ext
    exact Prod.ext (Hom.ext fun _ => rfl) rfl
  have he : line false = line true :=
    (Hom.at s.left (line false)).symm.trans
      ((congrArg s.inv.app same).trans (Hom.at s.left (line true)))
  have h : false = true := congrArg (fun f => f.app (top 0 0, constAt 1) 0 0) he
  cases h

theorem separates : Wall p ∧ ¬ Nonempty (Strict p) :=
  ⟨(directed p fib).mpr left, not_strict⟩

end NonStrict
end RSTT.Simplicial.Transfer.Reedy
