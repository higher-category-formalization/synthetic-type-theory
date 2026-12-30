import Semantics.Relative

/-!
# Small observations of ordinary functions

A value is a set of tokens. One arrow token records a small demand on
an argument and one observation of the result. This avoids a negative
recursive occurrence of the carrier. Pair projections and evaluation at
a point read individual tokens. Ordinary β needs a small support lemma
for arbitrary raw terms, including applications under binders.
-/
namespace RSTT.Semantics.Graph
open RSTT.Ordinary RSTT.Interpretation
open Relative (push tail push_tail pull_weaken pull_lift pull_single)
universe u v w

/-- Restrict to finite tests, or allow tests indexed by any small type.
Both choices support ordinary abstraction. -/
structure Ground extends Relative.Ground.{v} where
  finiteOnly : Bool

variable {S : Signature} {T : Theory S} {M : Interpretation.{u} S} {G : Ground.{v}}
  {n m k l i j : Nat} {I : Cube S}

noncomputable section
open Classical

/-- A list suffices for the finite variant. The small variant lets a
graph demand observations over any index type at the input levels. -/
structure Test (M : Interpretation.{u} S) (G : Ground.{v}) (α : Type w) where
  Index : Type (max u v)
  get : Index → α
  finite : G.finiteOnly = true → ∃ l : List Index, ∀ i, i ∈ l

namespace Test
variable {α : Type w}

def nil : Test M G α :=
  ⟨PEmpty, PEmpty.elim, fun _ => ⟨[], (fun i => PEmpty.elim i)⟩⟩

def one (t : α) : Test M G α :=
  ⟨PUnit, fun _ => t, fun _ => ⟨[PUnit.unit], fun i => by cases i; simp⟩⟩

def sum (d e : Test M G α) : Test M G α :=
  ⟨Sum d.Index e.Index, Sum.elim d.get e.get, by
    intro p
    obtain ⟨l, u⟩ := d.finite p
    obtain ⟨r, v⟩ := e.finite p
    refine ⟨l.map Sum.inl ++ r.map Sum.inr, ?_⟩
    rintro (i | i)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨i,u i,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨i,v i,rfl⟩)⟩

def bind (d : Test M G α) (f : d.Index → Test M G α) : Test M G α :=
  ⟨Σ i, (f i).Index, fun s => (f s.1).get s.2, by
    intro p
    obtain ⟨l, u⟩ := d.finite p
    let r := fun i => choose ((f i).finite p)
    refine ⟨l.flatMap (fun i => (r i).map (Sigma.mk i)), ?_⟩
    rintro ⟨i,j⟩
    exact List.mem_flatMap.mpr ⟨i,u i,List.mem_map.mpr
      ⟨j, choose_spec ((f i).finite p) j, rfl⟩⟩⟩

end Test

/-- The shape index for a section is carried by its type. -/
inductive Token (M : Interpretation S) (G : Ground) where
  | atom (x : G.carrier)
  | left (t : Token M G)
  | right (t : Token M G)
  | atPt (x : Val M.Carrier) (t : Token M G)
  | arrow (demand : Test M G (Token M G)) (result : Token M G)

abbrev Obs (M : Interpretation S) (G : Ground) := Token M G → Prop
abbrev Store (M : Interpretation S) (G : Ground) (m : Nat) := Fin m → Obs M G

def ground (x : G.carrier) : Obs M G := fun t => t = .atom x

def pair (a b : Obs M G) : Obs M G
  | .left t => a t
  | .right t => b t
  | _ => False
def left (v : Obs M G) : Obs M G := fun t => v (.left t)
def right (v : Obs M G) : Obs M G := fun t => v (.right t)

def sectionVal (f : Val M.Carrier → Obs M G) : Obs M G
  | .atPt x t => f x t
  | _ => False
def atPt (v : Obs M G) (x : Val M.Carrier) : Obs M G := fun t => v (.atPt x t)

abbrev Demand (M : Interpretation S) (G : Ground) := Test M G (Token M G)
def observed (d : Demand M G) : Obs M G := fun t => ∃ i, t = d.get i
def Has (a : Obs M G) (d : Demand M G) : Prop := ∀ i, a (d.get i)
def app (f a : Obs M G) : Obs M G :=
  fun t => ∃ d, f (.arrow d t) ∧ Has a d
def lam (F : Obs M G → Obs M G) : Obs M G
  | .arrow d t => F (observed d) t
  | _ => False

theorem const_beta (v x : Obs M G) : app (lam (fun _ => v)) x = v := by
  funext t
  apply propext
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨.nil, h, (fun i => PEmpty.elim i)⟩⟩

/-- Evaluation is a function of syntax and environments only. The
domain annotation of a λ is unnecessary here. The value of every path
is identified by the interpretation of the identity type. -/
def term {n m : Nat} (ρ : M.Env n) (γ : Store M G m) : Tm S n m → Obs M G
  | .var i => γ i
  | .unit | .abort | .refl _ => ground G.star
  | .lam b => lam fun v => term ρ (push γ v) b
  | .app f a => app (term ρ γ f) (term ρ γ a)
  | .j _ d => lam fun _ => lam fun _ => term ρ γ d
  | .pair a b => pair (term ρ γ a) (term ρ γ b)
  | .fst w => left (term ρ γ w)
  | .snd w => right (term ρ γ w)
  | .glue p _ a b => if M.test ρ p then term ρ γ a else term ρ γ b
  | .extLam _ b => sectionVal fun x => term (push ρ x) γ b
  | .eval f s => atPt (term ρ γ f) (M.eval ρ s)

section Support

variable {a : Obs M G} {f : Demand M G → Obs M G}

/-- Sufficiently many observations of a fixed argument force a proposition. -/
def Forced (a : Obs M G) (P : Demand M G → Prop) :=
  ∃ d, Has a d ∧ ∀ k, Has (observed k) d → P k

theorem forced_const {P : Prop} (h : P) : Forced a (fun _ => P) :=
  ⟨.nil, (fun i => PEmpty.elim i), fun _ _ => h⟩

theorem Forced.map {P Q : Demand M G → Prop}
    (p : Forced a P) (k : ∀ d, P d → Q d) : Forced a Q :=
  let ⟨l, u, w⟩ := p
  ⟨l, u, fun d h => k d (w d h)⟩

theorem Forced.and {P Q : Demand M G → Prop}
    (p : Forced a P) (q : Forced a Q) : Forced a (fun d => P d ∧ Q d) := by
  obtain ⟨l, u, w⟩ := p
  obtain ⟨r, v, z⟩ := q
  exact ⟨l.sum r, (fun i => by cases i with | inl x => exact u x | inr y => exact v y),
    fun k h => ⟨w k (fun i => h (.inl i)), z k (fun i => h (.inr i))⟩⟩

theorem Forced.has {v : Obs M G}
    (p : ∀ t, v t → Forced a (fun k => f k t)) (d : Demand M G)
    (h : Has v d) : Forced a (fun k => Has (f k) d) := by
  have q := fun i => p (d.get i) (h i)
  let e := fun i => choose (q i)
  have u := fun i => choose_spec (q i)
  refine ⟨d.bind e, (fun j => (u j.1).1 j.2), ?_⟩
  intro k w i
  exact (u i).2 k (fun j => w ⟨i,j⟩)

/-- Approximation in a single parameter, possibly under more binders. -/
structure Approx (a v : Obs M G) (f : Demand M G → Obs M G) : Prop where
  upper : ∀ k, Has a k → ∀ t, f k t → v t
  support : ∀ t, v t → Forced a (fun k => f k t)

theorem Approx.const (v : Obs M G) : Approx a v (fun _ => v) :=
  ⟨fun _ _ _ h => h, fun _ h => forced_const h⟩

theorem approxId (a : Obs M G) : Approx a a observed := by
  constructor
  · rintro k u _ ⟨i,rfl⟩
    exact u i
  · exact fun t h => ⟨.one t, fun _ => h, fun _ w => w PUnit.unit⟩

theorem Approx.read {v : Obs M G}
    (u : Approx a v f) (g : Token M G → Token M G) :
    Approx a (v ∘ g) (fun k => f k ∘ g) :=
  ⟨fun k h t => u.upper k h (g t), fun t => u.support (g t)⟩

theorem Approx.abstract {F : Obs M G → Obs M G} {H : Demand M G → Obs M G → Obs M G}
    (b : ∀ x, Approx a (F x) (fun k => H k x)) :
    Approx a (lam F) (fun k => lam (H k)) := by
  constructor
  · intro k h t
    cases t <;> try exact id
    exact (b _).upper k h _
  · intro t h
    cases t <;> try exact False.elim h
    exact (b _).support _ h

theorem Approx.apply {v w : Obs M G} {g : Demand M G → Obs M G}
    (p : Approx a v f) (q : Approx a w g) :
    Approx a (app v w) (fun k => app (f k) (g k)) := by
  constructor
  · rintro k h t ⟨d, u, z⟩
    exact ⟨d, p.upper k h _ u, fun i => q.upper k h _ (z i)⟩
  · rintro t ⟨d, u, z⟩
    apply ((p.support _ u).and (Forced.has q.support d z)).map
    exact fun _ e => ⟨d, e⟩

theorem term_approx {n m : Nat} (ρ : M.Env n) (b : Tm S n m)
    (γ : Store M G m) (δ : Demand M G → Store M G m)
    (u : ∀ i, Approx a (γ i) (fun k => δ k i)) :
    Approx a (term ρ γ b) (fun k => term ρ (δ k) b) := by
  match b with
  | .var i => exact u i
  | .unit | .abort | .refl .. => exact .const _
  | .lam b =>
    apply Approx.abstract
    intro x
    apply term_approx
    intro i
    cases i using Fin.cases with
    | zero => exact .const _
    | succ i => exact u i
  | .app f b => exact (term_approx ρ f γ δ u).apply (term_approx ρ b γ δ u)
  | .j _ d => exact .abstract (fun _ => .abstract (fun _ => term_approx ρ d γ δ u))
  | .pair b c =>
    have p := term_approx ρ b γ δ u
    have q := term_approx ρ c γ δ u
    constructor
    · intro k h t
      cases t <;> try exact id
      · exact p.upper k h _
      · exact q.upper k h _
    · intro t h
      cases t <;> try exact False.elim h
      · exact p.support _ h
      · exact q.support _ h
  | .fst w => exact (term_approx ρ w γ δ u).read .left
  | .snd w => exact (term_approx ρ w γ δ u).read .right
  | .glue p _ b c =>
    by_cases h : M.test ρ p
    · simp only [term, ite_eq_left h]
      exact term_approx ρ b γ δ u
    · simp only [term, ite_eq_right h]
      exact term_approx ρ c γ δ u
  | .extLam _ b =>
    constructor
    · intro k h t
      cases t <;> try exact id
      exact (term_approx _ b γ δ u).upper k h _
    · intro t h
      cases t <;> try exact False.elim h
      exact (term_approx _ b γ δ u).support _ h
  | .eval f s => exact (term_approx ρ f γ δ u).read (.atPt (M.eval ρ s))
termination_by structural b

/-- Unrestricted ordinary β, as equality of the token sets themselves. -/
theorem beta (ρ : M.Env n) (γ : Store M G m) (b : Tm S n (m+1)) (x : Obs M G) :
    app (term ρ γ (.lam b)) x = term ρ (push γ x) b := by
  have h := term_approx (a := x) ρ b (push γ x) (fun k => push γ (observed k)) (by
    intro i
    cases i using Fin.cases with
    | zero => exact approxId x
    | succ => exact .const _)
  funext t
  apply propext
  constructor
  · rintro ⟨d, h₁, h₂⟩
    exact h.upper d h₂ _ h₁
  · intro p
    obtain ⟨d, u, w⟩ := h.support _ p
    exact ⟨d, w d (fun i => ⟨i,rfl⟩), u⟩

end Support

end
end RSTT.Semantics.Graph
