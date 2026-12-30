import Std

/-! An RS §§2–3 fragment testing addition of symbols and an order law
without changing the proof of point substitution. -/
namespace Proto.Signature

structure Sig where
  Atom : Type
  Const : Type
  Rel : Type
  constSort : Const → Atom
  relSort : Rel → Atom

inductive Cube (S : Sig) where
  | atom (a : S.Atom)
  | prod (a b : Cube S)

inductive Pt (S : Sig) (n : Nat) where
  | var (i : Fin n)
  | const (c : S.Const)
  | pair (a b : Pt S n)

variable {S : Sig} {n m k : Nat}
abbrev Ctx (S : Sig) (n : Nat) := Fin n → Cube S
abbrev Sub (S : Sig) (n m : Nat) := Fin n → Pt S m

inductive Typed (X : Ctx S n) : Pt S n → Cube S → Prop where
  | var (i) : Typed X (.var i) (X i)
  | const (c) : Typed X (.const c) (.atom (S.constSort c))
  | pair : Typed X a I → Typed X b J → Typed X (.pair a b) (.prod I J)

def Pt.sub (σ : Sub S n m) : Pt S n → Pt S m
  | .var i => σ i
  | .const c => .const c
  | .pair a b => .pair (a.sub σ) (b.sub σ)

def Fits (X : Ctx S n) (Y : Ctx S m) (σ : Sub S n m) :=
  ∀ i, Typed Y (σ i) (X i)

theorem Typed.sub {X : Ctx S n} {Y : Ctx S m} {σ : Sub S n m}
    {p : Pt S n} {I : Cube S} (d : Typed X p I) (h : Fits X Y σ) :
    Typed Y (p.sub σ) I := by
  induction d with
  | var i => exact h i
  | const c => exact .const c
  | pair _ _ ih jh => exact .pair ih jh

theorem Pt.comp (p : Pt S n) (σ : Sub S n m) (τ : Sub S m k) :
    (p.sub σ).sub τ = p.sub (fun i => (σ i).sub τ) := by
  induction p <;> simp_all [Pt.sub]

theorem Pt.sub_id (p : Pt S n) : p.sub Pt.var = p := by
  induction p <;> simp_all [Pt.sub]

inductive Tope (S : Sig) (n : Nat) where
  | eq (a b : Pt S n)
  | rel (r : S.Rel) (a b : Pt S n)
  | disj (p q : Tope S n)

def Tope.sub (σ : Sub S n m) : Tope S n → Tope S m
  | .eq a b => .eq (a.sub σ) (b.sub σ)
  | .rel r a b => .rel r (a.sub σ) (b.sub σ)
  | .disj p q => .disj (p.sub σ) (q.sub σ)

theorem Tope.comp (p : Tope S n) (σ : Sub S n m) (τ : Sub S m k) :
    (p.sub σ).sub τ = p.sub (fun i => (σ i).sub τ) := by
  induction p <;> simp_all [Tope.sub, Pt.comp]

theorem Tope.sub_id (p : Tope S n) : p.sub Pt.var = p := by
  induction p <;> simp_all [Tope.sub, Pt.sub_id]

inductive Form (X : Ctx S n) : Tope S n → Prop where
  | eq : Typed X a I → Typed X b I → Form X (.eq a b)
  | rel (r : S.Rel) : Typed X a (.atom (S.relSort r)) →
      Typed X b (.atom (S.relSort r)) → Form X (.rel r a b)
  | disj : Form X p → Form X q → Form X (.disj p q)

theorem Form.sub {X : Ctx S n} {Y : Ctx S m} {σ : Sub S n m}
    {p : Tope S n} (d : Form X p) (h : Fits X Y σ) : Form Y (p.sub σ) := by
  induction d with
  | eq a b => exact .eq (a.sub h) (b.sub h)
  | rel r a b => exact .rel r (a.sub h) (b.sub h)
  | disj _ _ ih jh => exact .disj ih jh

-- A rule is a well-formed sequent in a fixed point context.
structure Law (S : Sig) where
  arity : Nat
  ctx : Ctx S arity
  premises : List (Tope S arity)
  inputs : ∀ p ∈ premises, Form ctx p
  body : Tope S arity
  wf : Form ctx body

inductive Entails (allowed : Law S → Prop) (X : Ctx S n) :
    List (Tope S n) → Tope S n → Prop where
  | hyp : p ∈ Φ → Form X p → Entails allowed X Φ p
  | inst (l : Law S) {σ : Sub S l.arity n} :
      allowed l → Fits l.ctx X σ →
      (∀ p ∈ l.premises, Entails allowed X Φ (p.sub σ)) →
      Entails allowed X Φ (l.body.sub σ)
  | casesOr : Entails allowed X Φ (.disj p q) →
      Entails allowed X (p :: Φ) r → Entails allowed X (q :: Φ) r →
      Entails allowed X Φ r

theorem Entails.sub {allowed : Law S → Prop} {X : Ctx S n} {Y : Ctx S m}
    {σ : Sub S n m} {Φ : List (Tope S n)} {p : Tope S n}
    (d : Entails allowed X Φ p) (h : Fits X Y σ) :
    Entails allowed Y (Φ.map (Tope.sub σ)) (p.sub σ) := by
  induction d with
  | hyp mem wf => exact .hyp (List.mem_map_of_mem mem) (wf.sub h)
  | inst l ok fit _ ih =>
    rw [Tope.comp]
    refine .inst l ok (fun i => (fit i).sub h) ?_
    exact fun p hp => (Tope.comp p _ _ ▸ ih p hp)
  | casesOr _ _ _ ih jh kh => exact .casesOr ih jh kh

theorem Law.self {allowed : Law S → Prop} (l : Law S) (ok : allowed l) :
    Entails allowed l.ctx l.premises l.body := by
  rw [← l.body.sub_id]
  refine .inst l ok (fun i => .var i) ?_
  intro p hp
  rw [Tope.sub_id]
  exact .hyp hp (l.inputs p hp)

example {X : Ctx S n} {Y : Ctx S m} {σ : Sub S n m} (h : Fits X Y σ)
    {a b : Pt S n} {I : Cube S} (ha : Typed X a I) (hb : Typed X b I) :
    Entails (fun _ => False) Y [.eq (a.sub σ) (b.sub σ)] (.eq (a.sub σ) (b.sub σ)) := by
  have d : Entails (fun _ => False) X [.eq a b] (.eq a b) :=
    .hyp (by simp) (.eq ha hb)
  exact d.sub h

namespace Simplicial

abbrev sig : Sig := ⟨Unit, Bool, Unit, fun _ => (), fun _ => ()⟩
abbrev interval : Cube sig := .atom ()
abbrev le (x y : Pt sig n) : Tope sig n := .rel () x y
def totality : Law sig where
  arity := 2
  ctx := fun _ => interval
  premises := []
  inputs := by simp
  body := .disj (le (.var 0) (.var 1)) (le (.var 1) (.var 0))
  wf := by
    have a : Typed (fun _ : Fin 2 => interval) (.var 0) interval := .var 0
    have b : Typed (fun _ : Fin 2 => interval) (.var 1) interval := .var 1
    exact .disj (.rel (S := sig) () a b) (.rel (S := sig) () b a)

theorem total (X : Ctx sig n) {x y : Pt sig n}
    (hx : Typed X x interval) (hy : Typed X y interval) :
    Entails (· = totality) X [] (.disj (le x y) (le y x)) := by
  let σ : Sub sig 2 n := fun i => if i.val = 0 then x else y
  have fit : Fits totality.ctx X σ := by
    intro i
    change Typed X (if i.val = 0 then x else y) interval
    split <;> assumption
  exact (totality.self (allowed := (· = totality)) rfl).sub fit

-- Substitute into an order derivation. The endpoint is only a constant.
example (X : Ctx sig n) (Y : Ctx sig m) {σ : Sub sig n m} (h : Fits X Y σ)
    {x : Pt sig n} (hx : Typed X x interval) :
    Entails (· = totality) Y []
      (.disj (le (x.sub σ) (.const true)) (le (.const true) (x.sub σ))) :=
  (total X hx (Typed.const (S := sig) (X := X) true)).sub h

abbrev triple : Ctx sig 3 := fun _ => interval
def transitivity : Law sig where
  arity := 3
  ctx := triple
  premises := [le (.var 0) (.var 1), le (.var 1) (.var 2)]
  inputs := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Form.rel (X := triple) () (.var 0) (.var 1)
    · exact Form.rel (X := triple) () (.var 1) (.var 2)
  body := le (.var 0) (.var 2)
  wf := Form.rel (X := triple) () (.var 0) (.var 2)

-- A second rule with hypotheses uses exactly the same substitution proof.
theorem trans {X : Ctx sig n} {σ : Sub sig 3 n} (h : Fits triple X σ) :
    Entails (· = transitivity) X [le (σ 0) (σ 1), le (σ 1) (σ 2)] (le (σ 0) (σ 2)) := by
  exact (transitivity.self (allowed := (· = transitivity)) rfl).sub h

end Simplicial
end Proto.Signature
