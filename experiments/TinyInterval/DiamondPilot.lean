import TinyInterval

/-! Vertex lifts need not vary coherently in a horizontal parameter. -/

namespace TinyInterval.Diamond

open Cell Ordered Classifier

inductive D where
  | z | u | v | t
  deriving DecidableEq

open D

instance : LE D := ⟨fun a b => a = z ∨ b = t ∨ a = b⟩
instance (a b : D) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a = z ∨ b = t ∨ a = b))

instance : Std.IsPreorder D where
  le_refl a := Or.inr (Or.inr rfl)
  le_trans a b c := by cases a <;> cases b <;> cases c <;> decide

instance : Std.IsPartialOrder D where
  le_antisymm a b := by cases a <;> cases b <;> decide

def rank : D → Fin 3
  | z => 0
  | u => 1
  | v | t => 2

def p : Map (nerve D) (nerve (Fin 3)) :=
  Ordered.map rank (by intro a b; cases a <;> cases b <;> decide)

abbrev point : Cell := ⟨0,0⟩

def first (a : D) (j : Fin 3) : D :=
  if j = 2 then (if a ≤ v then v else t) else if j = 1 then u else z

theorem first_spec (a : D) : ∀ j : Fin 3, rank a ≤ j →
    a ≤ first a j ∧ rank (first a j) = j ∧
    ∀ b, a ≤ b → rank b = j → first a j ≤ b := by
  intro j h
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl|rfl|rfl <;> revert h <;> cases a <;>
    intro h <;> try contradiction
  all_goals
    refine ⟨by decide, by decide, ?_⟩
    intro b
    cases b <;> decide

def edge (a b : D) (h : a ≤ b) : Cube D point.next where
  val x := if x.2 then b else a
  mono {x y} e := by
    rcases x with ⟨_,i⟩
    rcases y with ⟨_,j⟩
    cases i <;> cases j
    · exact Std.le_refl _
    · exact h
    · exact (Bool.false_ne_true (e.2 rfl)).elim
    · exact Std.le_refl _

/-- All ordinary edge requests have a unique local solution, including
the local test after restriction to *every* parameter cube. -/
theorem vertex_lifts (g : Cube (Fin 3) point.next) (a : Cube D point)
    (e : p.app _ a = g.pull (endpoint point false)) :
    Unique fun l => Lift p g a l ∧ (locally p).holds point l := by
  have src : rank (a.val ()) = g.val ((),false) :=
    congrArg (fun c : Cube (Fin 3) point => c.val ()) e
  obtain ⟨h,he,minimal⟩ := first_spec (a.val ()) (g.val ((),true))
    (src.symm ▸ g.step ())
  let k := edge _ _ h
  have hk : Lift p g a k := by
    constructor
    · apply Cube.ext
      rintro ⟨x,i⟩
      cases i
      · exact src
      · exact he
    · exact Cube.ext fun _ => rfl
  have loc : (locally p).holds point k := by
    intro P f b base common
    let l := k.pull (lift f)
    apply outer (l := l) (b := b) rfl base common
    intro x
    have init : b.val (x,false) = a.val () :=
      congrArg (fun c : Cube D P => c.val x) common
    exact minimal _ (init ▸ Cube.step b x)
      ((congrArg (fun c : Cube (Fin 3) P.next => c.val (x,true)) base).trans he)
  refine ⟨k,⟨hk,loc⟩,?_⟩
  rintro b ⟨hb,lb⟩
  exact Ordered.local_unique lb loc (hk.1.trans hb.1.symm) (hk.2.trans hb.2.symm)

theorem impossible (x : D) : rank x = 1 → x ≤ v → False := by
  cases x <;> decide

/-- Over 01 a lift must end at u. The competing diagonal 02 ends at v.
A coherent selection would produce an outer filler and hence u ≤ v. -/
theorem no_selection : ¬ Selected p (locally p) (Map.ident _) := by
  intro sel
  let l := edge z u (by decide)
  let b := edge z v (by decide)
  let g := p.app _ l
  let k := (p.app _ b).pull (endpoint point true)
  have le (x : Vertex point.dim) : g.val (x,true) ≤ k.val x := by exact (show (1 : Fin 3) ≤ 2 by decide)
  let σ := triangle g k le
  have low : σ.pull (bottom point) = g := triangle_bottom _ _ _
  have high : p.app _ b = σ.pull (diagonal point) := by
    apply Cube.ext
    rintro ⟨x,i⟩
    cases i <;> rfl
  obtain ⟨c,⟨hc,loc⟩,_⟩ := sel point g (l.pull (endpoint point false)) rfl
  have univ := Ordered.promote (P := point) (x := g) (l := c) sel hc.1 loc
  obtain ⟨a,⟨_,_,lo,hi⟩,_⟩ := univ point (ident point) σ low b high hc.2.symm
  have r : rank (c.val ((),true)) = 1 :=
    congrArg (fun d : Cube (Fin 3) point.next => d.val ((),true)) hc.1
  have s : a.val (((),true),false) = c.val ((),true) :=
    congrArg (fun d : Cube D point.next => d.val ((),true)) lo
  have t : a.val (((),true),true) = v :=
    congrArg (fun d : Cube D point.next => d.val ((),true)) hi
  apply impossible _ r
  rw [← s, ← t]
  exact Cube.step a ((),true)

/-- The failure occurs in coherent selection even with no fiber filter. -/
def accept : Test (nerve (Fin 3)) where
  holds _ _ := True
  restrict {_ _} _ {_} := id

theorem no_factor :
    ¬ ∃ F : Map (nerve (Fin 3)) (Cat p accept), (catTest p accept).forget.comp F = Map.ident _ :=
  fun h => no_selection ((factors_Cat _ _ _).mp h).2.2

theorem no_cocartesian : ¬ Cocartesian p accept (Map.ident _) :=
  fun h => no_selection ((cat_section p accept _).mp
    ((cat_iff (geometry p accept _) _).mpr h)).2.2

end TinyInterval.Diamond
