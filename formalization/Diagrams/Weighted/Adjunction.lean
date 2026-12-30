import Simplicial.Lifts

/-!
# Weighted limits of simplicial spaces

The vertical n-simplices of the weighted limit {K,X} are maps
K ⊠ Δ[n] → X. We prove the adjunction at every parameter space,
with naturality and the induced bijection on lifting problems.
-/
namespace RSTT.Simplicial.Transfer.Weighted
open Double
universe u v w x t s

variable {A : Space.{u}} {B : Space.{v}} {C : Space.{w}} {D : Space.{x}}
  {X : Double.{t}} {Y : Double.{s}}

def idMap (A : Space) : Map A A := ⟨fun a => a, fun _ _ => rfl⟩

theorem atLevel {f g : Map A B} (h : f = g) {m} (z : A.level m) : f.app z = g.app z :=
  congrArg (fun k : Map A B => k.app z) h

def external (i : Map A B) (j : Map C D) : Hom (box A C) (box B D) where
  app z := (i.app z.1, j.app z.2)
  nat a b z := Prod.ext (i.nat a z.1) (j.nat b z.2)

def push {m n} (a : Arrow m n) : Map (standard m) (standard n) :=
  ⟨a.comp, fun _ _ => rfl⟩

def limit (A : Space.{u}) (X : Double.{t}) : Space where
  level n := Hom (box A (standard n)) X
  pull f z := z.comp (external (idMap A) (push f))
  id _ := rfl
  comp _ _ _ := rfl

def restriction (i : Map A B) (X : Double.{t}) : Map (limit B X) (limit A X) where
  app {n} z := z.comp (external i (idMap (standard n)))
  nat _ _ := rfl

def image (A : Space.{u}) (f : Hom X Y) : Map (limit A X) (limit A Y) :=
  ⟨fun z => f.comp z, fun _ _ => rfl⟩

def transpose (f : Hom (box A B) X) : Map B (limit A X) where
  app b := {
    app := fun z => f.app (z.1, B.pull z.2 b)
    nat := by
      intro k l m n a c z
      refine Eq.trans ?_ (f.nat a c (z.1, B.pull z.2 b))
      exact congrArg f.app (Prod.ext rfl (B.comp z.2 c b).symm) }
  nat a b := by
    apply Hom.ext
    intro m n z
    exact congrArg f.app (Prod.ext rfl (B.comp a z.2 b))

def untranspose (f : Map B (limit A X)) : Hom (box A B) X where
  app {m n} z := (f.app z.2).app (z.1, Arrow.id n)
  nat := by
    intro k l m n a b z
    change (f.app (B.pull b z.2)).app (A.pull a z.1, Arrow.id l) =
      X.pull a b ((f.app z.2).app (z.1, Arrow.id n))
    rw [f.nat]
    exact (f.app z.2).nat a b (z.1, Arrow.id n)

theorem untranspose_transpose (f : Hom (box A B) X) : untranspose (transpose f) = f :=
  Hom.ext fun z => congrArg f.app (Prod.ext rfl (B.id z.2))

theorem transpose_untranspose (f : Map B (limit A X)) : transpose (untranspose f) = f := by
  apply Map.ext
  intro n b
  apply Hom.ext
  intro k l z
  exact congrArg (fun g : Hom (box A (standard l)) X => g.app (z.1, Arrow.id l))
    (f.nat z.2 b)

theorem natural_weight (i : Map A B) (f : Hom (box B C) X) :
    transpose (f.comp (external i (idMap C))) = (restriction i X).comp (transpose f) :=
  rfl

theorem natural_parameter (j : Map C D) (f : Hom (box B D) X) :
    transpose (f.comp (external (idMap B) j)) = (transpose f).comp j :=
  Map.ext fun z => Hom.ext fun x => congrArg f.app (Prod.ext rfl (j.nat x.2 z))

theorem natural_target (f : Hom (box A B) X) (p : Hom X Y) :
    transpose (p.comp f) = (image A p).comp (transpose f) := rfl

def HasLift (i : Map A B) (p : Map C D) : Prop :=
  ∀ (f : Map A C) (g : Map B D), p.comp f = g.comp i →
  ∃ l : Map B C, l.comp i = f ∧ p.comp l = g

/-- The two pieces are maps out of B ⊠ C and A ⊠ D agreeing on A ⊠ C. -/
def ExtendsBox (i : Map A B) (j : Map C D) (X : Double.{t}) : Prop :=
  ∀ (f : Hom (box B C) X) (g : Hom (box A D) X),
    f.comp (external i (idMap C)) = g.comp (external (idMap A) j) →
  ∃ l : Hom (box B D) X, l.comp (external (idMap B) j) = f ∧ l.comp (external i (idMap D)) = g

theorem box_lift (i : Map A B) (j : Map C D) (X : Double.{t}) :
    HasLift j (restriction i X) ↔ ExtendsBox i j X := by
  constructor
  · intro h f g e
    obtain ⟨l,t,r⟩ := h (transpose f) (transpose g)
      ((congrArg transpose e).trans (natural_parameter j g))
    exact ⟨untranspose l, (congrArg untranspose t).trans (untranspose_transpose f),
      (congrArg untranspose r).trans (untranspose_transpose g)⟩
  · intro h f g e
    obtain ⟨l,t,r⟩ := h (untranspose f) (untranspose g) (congrArg untranspose e)
    exact ⟨transpose l, (natural_parameter j l).symm.trans
      ((congrArg transpose t).trans (transpose_untranspose f)),
      (congrArg transpose r).trans (transpose_untranspose g)⟩

end RSTT.Simplicial.Transfer.Weighted
