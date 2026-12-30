import Semantics.Graph.Carrier

/-!
# Comparing the ordinary dependent product to external functions

Reading a graph at each typed argument gives an injection of the
interpreted Π into the Lean dependent function space. A sufficient
condition for surjectivity is that a small set of observations isolates
each representative among typed inputs, up to the domain PER.
-/
namespace RSTT.Semantics.Graph
open RSTT.Ordinary RSTT.Interpretation
open Relative (push tail push_tail pull_weaken pull_lift pull_single)
universe u v
variable {S : Signature} {T : Theory S} {M : Interpretation.{u} S} {G : Ground.{v}}
  {n m : Nat}

noncomputable section
open Classical

variable {B : Base T n} {Γ : Ctx S n m} {ρ : M.Env n} {γ δ : Store M G m}
  {A D : Ty S n m} {P Q : Ty S n (m+1)} {z : Judgment S n m}
  {a b c d : Tm S n m}

variable {R : Relation M G}

/-- Every typed value has a small positive test recognizing its class. -/
def Isolated (R : Relation M G) : Prop :=
  ∀ x, R x x → ∃ d, Has x d ∧ ∀ y, R y y → Has y d → R x y

theorem isolated_unit (ρ : M.Env n) (γ : Store M G m) :
    Isolated (rel ρ γ .unit) := by
  rintro _ ⟨x, rfl, _⟩
  refine ⟨.one (.atom x), fun _ => rfl, ?_⟩
  · rintro _ ⟨y, rfl, _⟩ h
    have e : Token.atom (M := M) (G := G) x = .atom y := h PUnit.unit
    cases e
    exact ⟨x, rfl, rfl⟩

theorem isolated_path (ρ : M.Env n) (γ : Store M G m) (A : Ty S n m) (a b : Tm S n m) :
    Isolated (rel ρ γ (.path A a b)) :=
  fun _ e => ⟨.nil, (fun i => PEmpty.elim i), fun _ _ _ => e⟩

/-- A graph can realize an arbitrary table on an isolated domain. -/
def table (p : PER R) (F : p.Carrier → Obs M G) : Obs M G := fun t =>
  ∃ x hx d s, t = .arrow d s ∧
    (∀ y, R y y → Has y d → R x y) ∧ F (p.element (x := x) hx) s

theorem table_beta (p : PER R) (j : Isolated R) (F : p.Carrier → Obs M G)
    (x : Obs M G) (hx : R x x) :
    app (table p F) x = F (p.element hx) := by
  funext s
  apply propext
  constructor
  · rintro ⟨d, ⟨y, hy, k, t, e, u, w⟩, r⟩
    cases e
    have eq := (p.equal (hx := hy) (hy := hx)).mpr (u x hx r)
    rw [← eq]
    exact w
  · intro e
    obtain ⟨d, u, v⟩ := j x hx
    exact ⟨d, ⟨x, hx, d, s, rfl, v, e⟩, u⟩

namespace Functions

variable (h : Good ρ γ γ (.pi A P))

abbrev Target (h : Good ρ γ γ (.pi A P)) :=
  (z : Fiber h.1) → Fiber (h.2 _ _ (rep z).property)

def evaluate (f : Fiber h) : Target h :=
  fun z => (h.2 _ _ (rep z).property).per.element ((rep f).property _ _ (rep z).property)

/-- For every Π, equality of the induced dependent functions suffices. -/
theorem injective (f g : Fiber h) (e : evaluate h f = evaluate h g) : f = g := by
  refine (rep_eq f).symm.trans (Eq.trans ?_ (rep_eq g))
  apply Quotient.sound
  intro x y r
  let z := h.1.per.element (h.1.per.ll r)
  have q : rel ρ γ A (rep z).val x := h.1.per.equal.mp (rep_eq z)
  have b := h.2 _ _ q
  have k := (h.2 _ _ (rep z).property).per.equal.mp (congrFun e z)
  have u := (rep f).property _ _ q
  have v := (rep g).property _ _ (h.1.per.trans q r)
  rw [← b.same]
  exact b.per.trans (b.per.symm u) (b.per.trans k v)

variable (j : Isolated (rel ρ γ A))

def observations (F : Target h) (z : Fiber h.1) := (rep (F z)).val

include j in
theorem tracked (F : Target h) :
    rel ρ γ (.pi A P) (table h.1.per (observations h F)) (table h.1.per (observations h F)) := by
  intro x y r
  rw [table_beta _ j _ x (h.1.per.ll r), table_beta _ j _ y (h.1.per.rr r)]
  have eq := (h.1.per.equal (hx := h.1.per.ll r) (hy := h.1.per.rr r)).mpr r
  rw [← eq]
  let z := h.1.per.element (h.1.per.ll r)
  have q : rel ρ γ A (rep z).val x := h.1.per.equal.mp (rep_eq z)
  rw [← (h.2 _ _ q).same]
  exact (rep (F z)).property

def realize (F : Target h) : Fiber h := h.per.element (tracked h j F)

theorem evaluate_realize (F : Target h) : evaluate h (realize h j F) = F := by
  funext z
  apply Eq.trans _ (rep_eq (F z))
  apply Quotient.sound
  have r := h.per.equal.mp (rep_eq (realize h j F))
  have e := r _ _ (rep z).property
  rw [table_beta _ j _ _ (rep z).property, rep_eq z] at e
  exact e

theorem realize_evaluate (f : Fiber h) : realize h j (evaluate h f) = f :=
  injective h _ _ (evaluate_realize h j _)

private theorem heq {R Q : Relation M G} (s : PER R) (t : PER Q)
    {x y : Obs M G} (p : R x x) (q : Q y y) (k : R = Q) (r : R x y) :
    HEq (s.element p) (t.element q) := by
  subst Q
  exact heq_of_eq (Quotient.sound r)

section Interpretation
variable (ok : M.Models T) (w : Valid B Γ ρ γ γ)

/-- The interpreted λ evaluated at an arbitrary semantic input agrees
with the interpretation of its body in the extended environment. -/
theorem lambda (s : IsType B Γ A) {b : Tm S n (m+1)}
    (d : HasType B (Γ.snoc A) b P) (z : Fiber (formed ok w s)) :
    evaluate (formed ok w (s.piF d.regular.out)) (interpret ok w (.lam s d)) z =
      interpret ok (w.extend (formed ok w s) (rep z).property) d := by
  let k := formed ok w (s.piF d.regular.out)
  have q := k.per.equal.mp (rep_eq (interpret ok w (.lam s d)))
  have e := q _ _ (rep z).property
  rw [beta] at e
  exact Quotient.sound e

/-- Application changes the codomain from the representative used by
evaluation to the syntactically substituted fiber. Its graph values are
equal in that fiber. -/
theorem application (f : HasType B Γ a (.pi A P)) (t : HasType B Γ b A) :
    HEq (evaluate (formed ok w f.regular.out) (interpret ok w f) (interpret ok w t))
      (interpret ok w (.app f t)) := by
  let k := formed ok w f.regular.out
  have r := k.1.per.equal.mp (rep_eq (interpret ok w t))
  have q := k.per.equal.mp (rep_eq (interpret ok w f))
  apply heq
  · rw [rel_sub, pullTerms_one]
    exact (k.2 _ _ r).same
  · exact q _ _ r

end Interpretation
end Functions

end
end RSTT.Semantics.Graph
