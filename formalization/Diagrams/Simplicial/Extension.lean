import Simplicial.Sample

/-!
# Unique parametrized horn fillers in ordinary nerves

The extra horizontal dimension parametrizes a path of composable pairs.
The long edge passes through the middle row of the diagram. Its agreement
with every other factorization uses naturality and associativity.
-/
namespace RSTT.Simplicial.Transfer.Cat
open Double
universe u v w
variable {C : Cat.{u,v}} {W : Double.{w}} {m n k l d : Nat}

def Node.map (a : Arrow k m) (x : Node k) : Node m := ⟨a x.i, x.j⟩
theorem Node.Goes.map (a : Arrow k m) {x y : Node k} (h : x.Goes y) :
    (x.map a).Goes (y.map a) := ⟨a.mono h.1, h.2⟩

namespace Sample
open Node

variable {P : Range} (F : Sample P W C) (z : W.level m n)

theorem read_change (a : Arrow k m) (b : Arrow l n) (r : Arrow d k) (s : Arrow d 2)
    (p : P s) : F.read (W.pull a b z) r s p = F.read z (a.comp r) s p := by
  unfold read
  have e := F.nat (.id d) b (W.pull (a.comp r) (.id n) z) s p
  rw [W.comp] at e ⊢
  exact e

theorem edge_change (a : Arrow k m) (b : Arrow l n) {x y : Node k} (h : x.Goes y) (p : x.Short y) :
    (F.strips (W.pull a b z)).edge x y h p = (F.strips z).edge (x.map a) (y.map a) (h.map a) p := by
  let q := F.strip (Arrow.two h.2) p
  exact congrArg (fun e : C.String 1 => e.mor 0 1 (by decide))
    ((F.read_change z a b (.two h.1) (.two h.2) q).trans (F.read_eq z (a.select h.1) rfl))

theorem full_change (a : Arrow k m) (b : Arrow l n) {x y : Node k} (h : x.Goes y) :
    (F.strips (W.pull a b z)).full x y h = (F.strips z).full (x.map a) (y.map a) (h.map a) := by
  by_cases p : x.Short y
  · rw [Strips.direct _ h p, Strips.direct _ (h.map a) p]
    exact F.edge_change z a b h p
  · rw [Strips.long _ h p, Strips.long _ (h.map a) p]
    exact congr (congrArg C.seq (F.edge_change z a b (split h p).1 (into x y)))
      (F.edge_change z a b (split h p).2 (out y y))

abbrev node (a : Arrow m 2) (i : Fin (m+1)) : Node m := ⟨i, a i⟩

theorem goes (a : Arrow m 2) {i j : Fin (m+1)} (h : i ≤ j) :
    (node a i).Goes (node a j) := ⟨h, a.mono h⟩

def fillAt (a : Arrow m 2) : C.String m where
  obj i := F.obj z (node a i)
  mor i j h := (F.strips z).full (node a i) (node a j) (goes a h)
  src _ _ h := (F.strips z).first (goes a h)
  tgt _ _ h := (F.strips z).last (goes a h)
  id i := (F.strips z).unit (node a i)
  seq _ _ _ h e := (F.strips z).compose (goes a h) (goes a e)

omit z in
def fill : TriangleMap W C where
  app t := F.fillAt t.1 t.2
  nat a b t := by
    apply String.ext
    · intro i
      exact congrArg (fun y : C.String 0 => y.obj 0)
        (F.read_change t.1 a b (.vertex i) (.vertex ((show Arrow _ 2 from t.2) (a i))) (F.strip _ (Nat.le_succ _)))
    · intro i j e
      exact F.full_change t.1 a b (goes (t.2.comp a) e)

theorem full_mor {x y : Node m} (h : x.Goes y) (p : P (Arrow.two h.2))
    (bridge : ∀ l : ¬x.Short y,
      P (Arrow.three (split h l).1.2 (split h l).2.2)) :
    (F.strips z).full x y h = F.mor z x y h p := by
  by_cases r : x.Short y
  · exact Strips.direct _ h r
  · rw [Strips.long _ h r]
    exact F.edge_comp z (split h r).1 (split h r).2
      (F.strip _ (into x y)) (F.strip _ (out y y)) p (bridge r)

/-- If a simplex is already given, extension recovers it whenever all
its long edges can be split in the given subobject. -/
theorem fillAt_eq (a : Arrow m 2) (p : P a)
    (bridge : ∀ (i j : Fin (m+1)) (h : i ≤ j) (l : ¬(node a i).Short (node a j)),
      P (Arrow.three (split (goes a h) l).1.2 (split (goes a h) l).2.2)) :
    F.fillAt z a = F.app z a p := by
  have r : F.read z (.id m) a p = F.app z a p := by rw [read, W.id]
  refine Eq.trans ?_ r
  apply String.ext
  · intro i
    exact F.read_obj z (.id m) a p i
  · intro i j h
    have q : P (Arrow.two (a.mono h)) := by rw [← a.select h]; exact F.restrict p _
    exact (F.full_mor z (goes a h) q (bridge i j h)).trans (F.read_mor z (.id m) a p h q)

theorem short_in_horn {a : Arrow m 2} (p : Horn a) (i j : Fin (m+1)) :
    (node a i).Short (node a j) := by
  obtain ⟨t,h,e⟩ := p
  exact (show ∀ x y t : Fin 3, t ≠ 1 → x ≠ t → y ≠ t → y.val ≤ x.val + 1 by decide)
    _ _ t h (e i) (e j)

abbrev boundary (W : Double.{w}) := tensor (Hom.id W) (horizontal innerIncl)

theorem fill_right (f : HornMap W C) : (ofHorn f).fill.comp (boundary W) = f := by
  apply Hom.ext
  intro k l z
  exact (ofHorn f).fillAt_eq z.1 z.2.val z.2.property
    (fun i j _ h => False.elim (h (short_in_horn z.2.property i j)))

theorem fill_left (f : TriangleMap W C) : (ofHorn (f.comp (boundary W))).fill = f := by
  apply Hom.ext
  intro k l z
  exact (ofTriangle f).fillAt_eq z.1 z.2 trivial (fun _ _ _ _ => trivial)

end Sample
end RSTT.Simplicial.Transfer.Cat
