module

public import TriangulatedModel.ThresholdProbe

@[expose] public section
/-! A single comparison cover of the interval square suffices in
all dimensions. The test class is the image of the interval probes. -/

open CategoryTheory Limits
namespace RSTT.Threshold
universe u v w z
variable {C : Type w} [Category.{v} C] {A : Type z} [Lattice A] [BoundedOrder A]

/-- The comparison locus in the square, presented as the union of
two faces. The reflection tests only this one inclusion. -/
structure Faces (S : Reflection C) where
  I : C
  pair : C
  fst : pair ⟶ I
  snd : pair ⟶ I
  left : C
  right : C
  overlap : C
  union : C
  l : overlap ⟶ left
  r : overlap ⟶ right
  i : left ⟶ union
  j : right ⟶ union
  m : union ⟶ pair
  pushout : IsPushout l r i j
  localizes : Probe.LocalEquivalence S m

variable {S : Reflection C} (F : Faces S) (P : ℕ → Probe.{u} C)

def Realizations (n : ℕ) := (P n).simplex.obj F.I → Simplex A n → A

/-- Every pair of realizations comes from a point of the square.
Reading on either face gives the corresponding inequality. -/
structure Readings (A : Type z) [Lattice A] [BoundedOrder A] where
  read : ∀ n, Realizations (A := A) F P n
  pair : ∀ n (x y : (P n).simplex.obj F.I), ∃ t,
    (P n).simplex.map F.fst t = x ∧ (P n).simplex.map F.snd t = y
  left : ∀ n (t : (P n).simplex.obj F.left),
    read n ((P n).simplex.map ((F.i ≫ F.m) ≫ F.fst) t) ≤
    read n ((P n).simplex.map ((F.i ≫ F.m) ≫ F.snd) t)
  right : ∀ n (t : (P n).simplex.obj F.right),
    read n ((P n).simplex.map ((F.j ≫ F.m) ≫ F.snd) t) ≤
    read n ((P n).simplex.map ((F.j ≫ F.m) ≫ F.fst) t)

namespace Readings
variable {F P} (R : Readings F P A) (stable : ∀ n, (P n).Stable S)

def accepts {n : ℕ} (f : Simplex A n → A) := ∃ x, R.read n x = f

include stable in
theorem comparison {n : ℕ} (f g : Simplex A n → A)
    (hf : R.accepts f) (hg : R.accepts g) : f ≤ g ∨ g ≤ f := by
  obtain ⟨x,rfl⟩ := hf
  obtain ⟨y,rfl⟩ := hg
  obtain ⟨t,rfl,rfl⟩ := R.pair n x y
  rcases (P n).branches S (stable n) F.pushout F.m F.localizes t with ⟨a,rfl⟩|⟨b,rfl⟩
  · left
    have h := R.left n a
    rw [Functor.map_comp _ (F.i ≫ F.m),Functor.map_comp _ (F.i ≫ F.m)] at h
    exact h
  · right
    have h := R.right n b
    rw [Functor.map_comp _ (F.j ≫ F.m),Functor.map_comp _ (F.j ≫ F.m)] at h
    exact h

structure Basic : Prop where
  coord : ∀ {n} (k : ℕ) (_ : 0 < k) (_ : k ≤ n),
    R.accepts (fun x : Simplex A n => x.atIndex k)
  delete : ∀ {n k} (hk : k ≤ n) (f : Simplex A n → A), R.accepts f →
    R.accepts (f ∘ Simplex.erase hk)
  endpoints : ∀ {n} (f : Simplex A n → A), R.accepts f → ∀ k (hk : k ≤ n),
    f (Simplex.vertex k hk) = ⊥ ∨ f (Simplex.vertex k hk) = ⊤

def tests (h : R.Basic) (s : ∀ n, (P n).Stable S) : Tests A :=
  ⟨R.accepts,h.coord,h.delete,R.comparison s,h.endpoints⟩

theorem local_bounds [Nontrivial A] (h : R.Basic) (s : ∀ n, (P n).Stable S)
    (al : (R.tests h s).Algebra) {n : ℕ} {f : Simplex A n → A → A}
    (hf : (R.tests h s).Family f) {i : Simplex A n → A} (hi : R.accepts i) (x : Simplex A n) :
    f x ⊤ ⊓ i x ≤ f x (i x) ∧ f x (i x) ≤ f x ⊤ := by
  have b := (R.tests h s).unary al hf hi
  exact ⟨b.1 x,b.2 x⟩

end Readings
end RSTT.Threshold
end
