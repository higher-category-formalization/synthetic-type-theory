import DirectedTriangle.Equivalence

/-! The interval coordinates are the standard horizontal inner horn and simplex. -/
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Triangle
open Transfer Transfer.Double Families Families.Universe
open Transfer.Reedy hiding decode
open Split hiding proj
open UniverseExtension Families.Covariant Transfer.Geometric Inverse
universe u v w r
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096


namespace Label
variable {m n : ℕ}

def encode (x y : Fin 2) : Fin 3 := if y = 1 then 2 else if x = 1 then 1 else 0
def left (x : Fin 3) : Fin 2 := if x = 0 then 0 else 1
def right (x : Fin 3) : Fin 2 := if x = 2 then 1 else 0

def label {s : Bool} (z : Position s m) : Arrow m 2 :=
  ⟨fun i => encode (z.t i) (z.u i),fun e =>
    (show ∀ x y z w : Fin 2, x ≤ y → z ≤ w → encode x z ≤ encode y w by decide)
      _ _ _ _ (z.t.mono e) (z.u.mono e)⟩

def fst (a : Arrow m 2) : Arrow m 1 := ⟨fun i => left (a i),fun e =>
  (show ∀ x y, x ≤ y → left x ≤ left y by decide) _ _ (a.mono e)⟩
def snd (a : Arrow m 2) : Arrow m 1 := ⟨fun i => right (a i),fun e =>
  (show ∀ x y, x ≤ y → right x ≤ right y by decide) _ _ (a.mono e)⟩

def mk (s : Bool) (a : Arrow m 2) (h : s = true → Faces.In (fun k => k ≠ 1) a) :
    Position s m where
  t := fst a
  u := snd a
  le i := (show ∀ x, right x ≤ left x by decide) (a i)
  spine e := by
    obtain ⟨k,r,v⟩ := h e
    rcases (show ∀ k : Fin 3, k ≠ 1 → k = 0 ∨ k = 2 by decide) k r with rfl | rfl
    · exact .inr (Arrow.ext fun i => (show ∀ x, x ≠ 0 → left x = 1 by decide) _ (v i))
    · exact .inl (Arrow.ext fun i => (show ∀ x, x ≠ 2 → right x = 0 by decide) _ (v i))

theorem mk_label {s : Bool} (z : Position s m) {h} : mk s (label z) h = z :=
  Position.ext
    (Arrow.ext fun i => (show ∀ x y, y ≤ x → left (encode x y) = x by decide) _ _ (z.le i))
    (Arrow.ext fun i => (show ∀ x y, y ≤ x → right (encode x y) = y by decide) _ _ (z.le i))

theorem label_mk {s : Bool} (a : Arrow m 2) {h} : label (mk s a h) = a :=
  Arrow.ext fun i => (show ∀ x, encode (left x) (right x) = x by decide) (a i)

theorem thin (z : Position true m) : Faces.In (fun k => k ≠ 1) (label z) := by
  rcases z.spine rfl with e|e
  · refine ⟨2,by decide,fun i => ?_⟩
    change encode (z.t i) (z.u i) ≠ 2
    rw [e]
    exact (show ∀ x, encode x 0 ≠ 2 by decide) _
  · refine ⟨0,by decide,fun i => ?_⟩
    change encode (z.t i) (z.u i) ≠ 0
    rw [e]
    exact (show ∀ x, encode 1 x ≠ 0 by decide) _

def horn : Double.Equiv Spine (horiz innerHorn) where
  hom := ⟨fun z => ⟨label z,thin z⟩,fun _ _ _ => rfl⟩
  inv := ⟨fun z => mk true z.val (fun _ => z.property),fun _ _ _ => rfl⟩
  left z := mk_label z (h := fun _ => thin z)
  right z := Subtype.ext (label_mk z.val (h := fun _ => z.property))

def simplex : Double.Equiv Full (horiz (standard 2)) where
  hom := ⟨label,fun _ _ _ => rfl⟩
  inv := ⟨fun z => mk false z (fun e => Bool.noConfusion e),fun _ _ _ => rfl⟩
  left z := mk_label z (h := fun e => Bool.noConfusion e)
  right z := label_mk z (h := fun e => Bool.noConfusion e)

def hornSquare2 : Comparison inc (horizontal (inclusion horn₂₁InSimplex)) :=
  Comparison.trans (show Comparison inc (horizontal innerIncl) from
    ⟨horn,simplex,fun _ => rfl⟩) (liftSquare hornSquare)

def compare (X : Double.{u}) : Comparison (rs55 X) (restrict inc X) :=
  restrictionSquare hornSquare2 X

end Label


namespace Test
open Split.Restriction

def context {I : Cube sig} (D : Shape I) (X : Double.{u}) :
    Double.Equiv (space D (Split.forget X) (.id terminal)) (Double.power (horiz (shape D)) X) where
  hom := value D _ _
  inv := constantInverse D X
  left z := Hom.at (left_inverse D X) z
  right _ := rfl

def comparison (X : Double.{u}) : Comparison
    (Fibers.total (morphism horn₂₁InSimplex (Split.forget X) (.id terminal))) (rs55 X) :=
  ⟨context _ _,context _ _,fun _ => rfl⟩

theorem trivial : Triv (rs55 Spaces.{u}) := by
  have h := (weak_size.{u+1,0} ((comparison Spaces.{u}).trans
    (Label.compare Spaces))).mpr spine_weak
  exact (trivial_iso (compare Spaces)).mp
    ((trivial_iff _ _ (constant_fib DirectedUniverse.fibrant)).mp h)
end Test

theorem segal_space : IsSegalSpace (obj Spaces.{u}) :=
  (shape_a21 _).mpr ⟨DirectedUniverse.fibrant,Test.trivial⟩

theorem trivial : Triv forget.{u} :=
  ((rectangleTest _).symm.trans ((Label.compare Spaces).test.trans (rectangleTest _))).mp Test.trivial

end
end RSTT.Simplicial.DirectedUniverse.Triangle
