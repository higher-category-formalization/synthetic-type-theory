import TriangulatedModel.ThickSeparation

/-! Every inequality visible at vertices holds on a finite
intersection of comparison loci. The variables compared are the
principal upsets of the points of the parameter shape. -/

open CategoryTheory Opposite TinyInterval.Derived
open scoped Simplicial
namespace RSTT.IntervalSite
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {P Q R : Object}

theorem finitePoints (s : Shape) : Finite s.points := by
  induction s with
  | chain d => exact inferInstanceAs (Finite (Fin (d.len + 1)))
  | next s ih => exact inferInstanceAs (Finite (s.points × Fin 2))

def principal (x : Points P) : Value P := by
  classical
  exact standard (show Points P →o Fin 2 from
    ⟨fun y => if x ≤ y then 1 else 0,by
       intro y z h
       change (if x ≤ y then (1 : Fin 2) else 0) ≤ if x ≤ z then 1 else 0
       split
       · rename_i k
         rw [ite_eq_left (k.trans h)]
       · exact Fin.zero_le _⟩)

def Sorted (p : Q ⟶ P) := ∀ x y : Points P,
  reindex p (principal x) ≤ reindex p (principal y) ∨
  reindex p (principal y) ≤ reindex p (principal x)

theorem comparable_pairs (p : Q ⟶ P) (s : Sorted p) (z : Points Q × Points Q) :
    (p.pair z).1 ≤ (p.pair z).2 ∨ (p.pair z).2 ≤ (p.pair z).1 := by
  classical
  let u := (p.pair z).1
  let v := (p.pair z).2
  change u ≤ v ∨ v ≤ u
  rcases s u v with h | h
  · right
    have e := (h.2 z).1
    change (if u ≤ u then (1 : Fin 2) else 0) ≤ (if v ≤ u then 1 else 0) at e
    by_contra k
    rw [ite_eq_left le_rfl,ite_eq_right k] at e
    exact absurd e (by decide)
  · left
    have e := (h.2 z).2
    change (if v ≤ v then (1 : Fin 2) else 0) ≤ (if u ≤ v then 1 else 0) at e
    by_contra k
    rw [ite_eq_left le_rfl,ite_eq_right k] at e
    exact absurd e (by decide)

theorem sorted_le (p : Q ⟶ P) (s : Sorted p) (f g : Value P)
    (h : f.base ≤ g.base) : reindex p f ≤ reindex p g := by
  refine ⟨fun x => h (p.base x),?_⟩
  intro z
  have c := comparable_pairs p s z
  let u := (p.pair z).1
  let v := (p.pair z).2
  change (show Fin 2 × Fin 2 from f.pair (u,v)) ≤ g.pair (u,v)
  rw [f.agrees u v c,g.agrees u v c]
  exact ⟨h u,h v⟩

theorem sorted_eq (p : Q ⟶ P) (s : Sorted p) (f g : Value P)
    (h : f.base = g.base) : reindex p f = reindex p g :=
  le_antisymm (sorted_le p s f g h.le) (sorted_le p s g f h.ge)

theorem sorted_polynomial (p : Q ⟶ next P) (s : Sorted p) (f : Value (next P)) :
    reindex p f = reindex p (polynomial f) :=
  sorted_eq p s _ _ (normal_base f)

def high (f : Value (next P)) := reindex (drop P) (finish f)

def Bounds (f : Value (next P)) (p : Q ⟶ next P) :=
  reindex p (high f) ⊓ reindex p (axis P : Value (next P)) ≤ reindex p f ∧
  reindex p f ≤ reindex p (high f)

theorem base_upper (f : Value (next P)) : f.base ≤ (high f).base := by
  rintro ⟨x,t⟩
  exact f.base.monotone (show (x,t) ≤ (x,(1 : Fin 2)) from ⟨le_rfl,by change t ≤ (1 : Fin 2); omega⟩)

theorem sorted_bounds (p : Q ⟶ next P) (s : Sorted p) (f : Value (next P)) : Bounds f p := by
  refine ⟨?_,sorted_le p s _ _ (base_upper f)⟩
  rw [sorted_polynomial p s f,polynomial,map_sup,map_inf]
  exact le_sup_right

end
end RSTT.IntervalSite
