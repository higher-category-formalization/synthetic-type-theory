import Simplicial.Nerve

/-!
# Reading a parametrized horn

Samples model diagrams on either the horn or the simplex. The action on
vertices, edges and triangles commutes with simplicial operators, even
if the parameter W is a varying bisimplicial set.
-/
namespace RSTT.Simplicial.Transfer
open Double
universe u v w
variable {m n k l d : Nat}

namespace Arrow

def two {i j : Fin (m+1)} (h : i ≤ j) : Arrow 1 m where
  fn a := if a.val = 0 then i else j
  mono := by intro a b p; split <;> split <;> omega

def three {i j k : Fin (m+1)} (h : i ≤ j) (e : j ≤ k) : Arrow 2 m where
  fn a := if a.val = 0 then i else if a.val = 1 then j else k
  mono := by intro a b p; split <;> split <;> repeat' first | omega | split

theorem pair_ext {a b : Arrow 1 m} (l : a 0 = b 0) (r : a 1 = b 1) : a = b := by
  apply Arrow.ext
  intro i
  rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i with rfl|rfl
  · exact l
  · exact r

theorem select (a : Arrow k m) {i j : Fin (k+1)} (h : i ≤ j) :
    a.comp (two h) = two (a.mono h) := pair_ext rfl rfl

end Arrow

namespace Cat

variable {C : Cat.{u,v}} {W : Double.{w}}

abbrev Range := ∀ {m : Nat}, Arrow m 2 → Prop

def Horn : Range := fun a => Faces.In (fun i => i ≠ 1) a
def Any : Range := fun _ => True

/-- A map with value in a nerve on a simplicial subset of Δ[2]. -/
structure Sample (P : Range) (W : Double.{w}) (C : Cat.{u,v}) where
  restrict : ∀ {m k} {b : Arrow k 2}, P b → ∀ f : Arrow m k, P (b.comp f)
  strip : ∀ {k} (b : Arrow k 2), (b (Fin.last k)).val ≤ (b 0).val + 1 → P b
  app : ∀ {m n}, W.level m n → ∀ b : Arrow m 2, P b → C.String m
  nat : ∀ {k l m n} (f : Arrow k m) (g : Arrow l n) (z : W.level m n)
    (b : Arrow m 2) (p : P b), app (W.pull f g z) (b.comp f) (restrict p f) = (app z b p).pull f

namespace Sample

theorem horn_strip (b : Arrow k 2) (e : (b (Fin.last k)).val ≤ (b 0).val + 1) : Horn b := by
  by_cases t : (b 0).val = 0
  · refine ⟨2, by decide, fun i h => ?_⟩
    have g := b.mono (show i ≤ Fin.last k from Nat.le_of_lt_succ i.isLt)
    rw [h] at g
    have : 2 ≤ (b (Fin.last k)).val := g
    omega
  · refine ⟨0, by decide, fun i h => ?_⟩
    have g := b.mono (Fin.zero_le i)
    rw [h] at g
    have : (b 0).val ≤ 0 := g
    omega

abbrev HornMap (W : Double.{w}) (C : Cat.{u,v}) :=
  Hom (prod W (horiz innerHorn)) (horiz C.nerve)

abbrev TriangleMap (W : Double.{w}) (C : Cat.{u,v}) :=
  Hom (prod W (horiz (standard 2))) (horiz C.nerve)

def ofHorn (F : HornMap W C) : Sample Horn W C where
  restrict p f := by obtain ⟨i,a,h⟩ := p; exact ⟨i,a,fun j => h (f j)⟩
  strip := horn_strip
  app z b p := F.app (z,⟨b,p⟩)
  nat f g z b p := F.nat f g (z,⟨b,p⟩)

def ofTriangle (F : TriangleMap W C) : Sample Any W C where
  restrict _ _ := trivial
  strip _ _ := trivial
  app z b _ := F.app (z,b)
  nat f g z b _ := F.nat f g (z,b)

open Node
variable {P : Range} (F : Sample P W C) (z : W.level m n)

/-- Probe a diagram at a monotone sequence of grid nodes. -/
def read (a : Arrow k m) (b : Arrow k 2) (p : P b) : C.String k :=
  F.app (W.pull a (.id n) z) b p

theorem read_nat (a : Arrow k m) (b : Arrow k 2) (p : P b) (r : Arrow d k) :
    F.read z (a.comp r) (b.comp r) (F.restrict p r) = (F.read z a b p).pull r := by
  unfold read
  rw [← F.nat r (.id n), W.comp]
  rfl

theorem read_eq {a a' : Arrow k m} {b b' : Arrow k 2} {p : P b} {p' : P b'}
    (h : a = a') (e : b = b') : F.read z a b p = F.read z a' b' p' := by
  cases h; cases e; rfl

def obj (x : Node m) : C.Obj :=
  (F.read z (.vertex x.i) (.vertex x.j) (F.strip _ (Nat.le_succ x.j.val))).obj 0

def mor (x y : Node m) (h : x.Goes y) (p : P (Arrow.two h.2)) : C.Mor :=
  (F.read z (.two h.1) (.two h.2) p).mor 0 1 (by decide)

def pos (a : Arrow k m) (b : Arrow k 2) (i : Fin (k+1)) : Node m := ⟨a i, b i⟩

theorem read_obj (a : Arrow k m) (b : Arrow k 2) (p : P b) (i : Fin (k+1)) :
    F.obj z (pos a b i) = (F.read z a b p).obj i :=
  congrArg (fun y : C.String 0 => y.obj 0) (F.read_nat z a b p (.vertex i))

theorem read_mor (a : Arrow k m) (b : Arrow k 2) (p : P b)
    {i j : Fin (k+1)} (h : i ≤ j) (q : P (Arrow.two (b.mono h))) :
    F.mor z (pos a b i) (pos a b j) ⟨a.mono h,b.mono h⟩ q = (F.read z a b p).mor i j h :=
  congrArg (fun y : C.String 1 => y.mor 0 1 (by decide))
    ((F.read_eq z (a.select h).symm (b.select h).symm).trans (F.read_nat z a b p (.two h)))

theorem edge_comp {x y t : Node m} (h : x.Goes y) (e : y.Goes t)
    (p : P (Arrow.two h.2)) (q : P (Arrow.two e.2)) (r : P (Arrow.two (h.trans e).2))
    (u : P (Arrow.three h.2 e.2)) :
    C.seq (F.mor z x y h p) (F.mor z y t e q) = F.mor z x t (h.trans e) r := by
  let a := Arrow.three h.1 e.1
  let b := Arrow.three h.2 e.2
  let s := F.read z a b u
  have f : F.mor z x y h p = s.mor 0 1 (by decide) :=
    F.read_mor z a b u (show (0 : Fin 3) ≤ 1 by decide) p
  have g : F.mor z y t e q = s.mor 1 2 (by decide) :=
    F.read_mor z a b u (show (1 : Fin 3) ≤ 2 by decide) q
  have l : F.mor z x t (h.trans e) r = s.mor 0 2 (by decide) :=
    F.read_mor z a b u (show (0 : Fin 3) ≤ 2 by decide) r
  exact (congr (congrArg C.seq f) g).trans ((s.seq 0 1 2 _ _).trans l.symm)

def strips : Strips C m where
  obj := F.obj z
  edge x y h p := F.mor z x y h (F.strip _ p)
  src x y h p :=
    ((F.read z (.two h.1) (.two h.2) (F.strip _ p)).src 0 1 (by decide)).trans
      (F.read_obj z (.two h.1) (.two h.2) (F.strip _ p) 0).symm
  tgt x y h p :=
    ((F.read z (.two h.1) (.two h.2) (F.strip _ p)).tgt 0 1 (by decide)).trans
      (F.read_obj z (.two h.1) (.two h.2) (F.strip _ p) 1).symm
  id x := by
    let a := Arrow.vertex x.i
    let b := Arrow.vertex x.j
    let p := F.strip b (Nat.le_succ x.j.val)
    exact (F.read_mor z a b p (Fin.le_refl 0) (F.strip _ (Nat.le_succ x.j.val))).trans
      ((F.read z a b p).id 0)
  seq x y t h e p q r := F.edge_comp z h e _ _ _ (F.strip _ r)

end Sample
end Cat
end RSTT.Simplicial.Transfer
