import Semantics.Graph.Functions

/-!
# A higher function space with a missing external functional

Take the pointed set ℕ as the interpretation of the current ground
type. The functional testing equality to the constant zero sequence
has no graph. Any positive response of a graph about that sequence
already follows from finitely many input tokens.
-/
namespace RSTT.Semantics.Graph.Limits

open Ordinary Simplicial

noncomputable section
open Classical

abbrev naturals : Ground := ⟨⟨Nat, 0⟩, true⟩
abbrev M := chain 1
abbrev V := Obs M naturals
abbrev ρ : M.Env 0 := Fin.elim0
abbrev γ : Store M naturals 0 := Fin.elim0
abbrev B : Base theory 0 := ⟨CubeCtx.empty, []⟩
abbrev N : Ty sig 0 0 := .unit
abbrev NN := N.arrow N

theorem valid : Valid B .nil ρ γ γ :=
  ⟨fun i => Fin.elim0 i, (fun _ h => by cases h), trivial⟩

def arrowType : IsType B .nil (NN.arrow N) :=
  let n : IsType B .nil N := .unitF (.nil .nil)
  let nn : IsType B .nil NN := .piF n (.unitF (.snoc (.nil .nil) n))
  .piF nn (.unitF (.snoc (.nil .nil) nn))

theorem h : Good ρ γ γ (NN.arrow N) := formed (chain_models 1) valid arrowType

def sequence (f : Nat → Nat) : V :=
  fun t => ∃ i : Nat, t = .arrow (.one (.atom i)) (.atom (f i))

theorem at_n (f : Nat → Nat) (n : Nat) :
    app (sequence f) (ground n) = ground (f n) := by
  funext t
  apply propext
  constructor
  · rintro ⟨d, ⟨i,e⟩, w⟩
    cases e
    have r : Token.atom (M := M) (G := naturals) i = .atom n := w PUnit.unit
    cases r
    rfl
  · intro e
    change t = .atom (f n) at e
    subst t
    exact ⟨.one (.atom n), ⟨n, rfl⟩, fun _ => rfl⟩

theorem represents (f : Nat → Nat) : rel ρ γ NN (sequence f) (sequence f) := by
  apply rel_arrow.mpr
  rintro _ _ ⟨n,rfl,rfl⟩
  rw [at_n]
  exact ⟨f n, rfl, rfl⟩

def input (f : Nat → Nat) : Fiber h.1 := h.1.per.element (represents f)

theorem determine {f g : Nat → Nat} (e : input f = input g) : f = g := by
  have r := rel_arrow.mp (h.1.per.equal.mp e)
  funext i
  have k := r (ground i) (ground i) ⟨i,rfl,rfl⟩
  rw [at_n, at_n] at k
  obtain ⟨_,u,v⟩ := k
  have same : ground (M := M) (G := naturals) (f i) (.atom (g i)) := by
    rw [u.trans v.symm]
    rfl
  exact (Token.atom.inj same).symm

private def key : Token M naturals → Nat
  | .arrow d _ => if h : Nonempty d.Index then
      match d.get (choice h) with
      | .atom n => n
      | _ => 0
    else 0
  | _ => 0

private theorem key_one (i : Nat) (t : Token M naturals) : key (.arrow (.one (.atom i)) t) = i := by
  rw [key, dite_eq_left (show Nonempty (Test.one (M := M) (G := naturals)
    (Token.atom (M := M) (G := naturals) i)).Index from ⟨PUnit.unit⟩)]
  rfl

private theorem bound (d : Demand M naturals) : ∃ n, ∀ i, key (d.get i) < n := by
  obtain ⟨l,u⟩ := d.finite rfl
  suffices ∃ n, ∀ i ∈ l, key (d.get i) < n by
    obtain ⟨n,h⟩ := this
    exact ⟨n, fun i => h i (u i)⟩
  clear u
  induction l with
  | nil => exact ⟨0, fun _ e => by cases e⟩
  | cons a xs ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨Nat.succ (max n (key (d.get a))), ?_⟩
    intro t e
    rcases List.mem_cons.mp e with rfl | p
    · exact Nat.lt_succ_of_le (Nat.le_max_right ..)
    · exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt (h t p)) (Nat.le_max_left ..))

abbrev zero : Nat → Nat := fun _ => 0

def output (z : Fiber h.1) : Nat := if z = input zero then 0 else 1

def test : Functions.Target h := fun z =>
  (h.2 _ _ (rep z).property).per.element (x := ground (output z)) ⟨output z,rfl,rfl⟩

theorem forced_zero (u : V) (e : app u (sequence zero) (.atom 0)) :
    ∃ f, f ≠ zero ∧ app u (sequence f) (.atom 0) := by
  obtain ⟨d,r,q⟩ := e
  obtain ⟨n,b⟩ := bound d
  let f := fun i => if i = n then 1 else 0
  refine ⟨f, ?_, d, r, ?_⟩
  · intro k
    have e := congrFun k n
    simp [zero,f] at e
  · intro j
    obtain ⟨i,t⟩ := q j
    have hi := b j
    rw [t, key_one] at hi
    have hn : i ≠ n := Nat.ne_of_lt hi
    exact ⟨i, by rw [show f i = zero i from ite_eq_right hn]; exact t⟩

/-- The external function test is never in the image of the canonical
evaluation of the actual quotient interpreting (unit → unit) → unit. -/
theorem missing (u : Fiber h) : Functions.evaluate h u ≠ test := by
  intro e
  have f (x : Nat → Nat) :
      app (rep u).val (sequence x) = ground (output (input x)) := by
    let z := input x
    have k := h.1.per.equal.mp (rep_eq z)
    have p := (rep u).property _ _ k
    have q := (h.2 _ _ (rep z).property).per.equal.mp (congrFun e z)
    obtain ⟨_, a, b⟩ := (h.2 _ _ (rep z).property).per.trans
      ((h.2 _ _ (rep z).property).per.symm p) q
    exact a.trans b.symm
  have r : app (rep u).val (sequence zero) (.atom 0) := by
    rw [f, output, ite_eq_left rfl]
    rfl
  obtain ⟨g,hg,w⟩ := forced_zero _ r
  rw [f, output, ite_eq_right (fun e => hg (determine e))] at w
  cases w

end
end RSTT.Semantics.Graph.Limits
