import OpenReedy.Legal

/-!
# Extending a table of dependent family assignments

A new family may be any display with a name over the existing generic
parameter telescope. Its argument environment was built *before* the
extension. Earlier entries and the semantic values of earlier readings
remain unchanged, including their tags.
-/
namespace RSTT.Simplicial.Split.Open
open Ordinary Transfer Transfer.Double Families Geometry
open Tagged (Elem)
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {L K : Profile} {t : Table.{u} L} {t' : Table.{u} K}
  {n m : Nat} {B : Stage n} {X : Double.{u}} {e : Env B m X}
  {i : Nat} {R Q : Arity sig}

namespace Table

def empty : Table.{u} [] := by
  intro i R h
  simp at h

/-- The second table preserves all entries of the first. -/
def Extends (t : Table.{u} L) (t' : Table.{u} K) : Prop :=
  ∀ {i R} (a : L[i]? = some R), ∃ a' : K[i]? = some R, t' a' = t a

theorem Extends.refl (t : Table.{u} L) : Extends (@t) (@t) := fun a => ⟨a,rfl⟩

theorem Extends.trans {M : Profile} {t'' : Table.{u} M}
    (f : Extends (@t) (@t')) (g : Extends (@t') (@t'')) : Extends (@t) (@t'') := by
  intro i R h
  obtain ⟨a,u⟩ := f h
  obtain ⟨b,v⟩ := g a
  exact ⟨b,v.trans u⟩

theorem keep (R : Arity sig) (a : L[i]? = some Q) : (L ++ [R])[i]? = some Q :=
  (List.getElem?_append_left (List.getElem?_eq_some_iff.mp a).choose).trans a

theorem last (L : Profile) (R : Arity sig) : (L ++ [R])[L.length]? = some R := by
  rw [List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

theorem old (h : i < L.length) (a : (L ++ [R])[i]? = some Q) : L[i]? = some Q :=
  (List.getElem?_append_left h).symm.trans a

theorem newest (h : ¬ i < L.length) (a : (L ++ [R])[i]? = some Q) :
    i = L.length ∧ R = Q := by
  have u := (List.getElem?_eq_some_iff.mp a).choose
  rw [List.length_append,List.length_singleton] at u
  have k : i = L.length := by omega
  subst i
  exact ⟨rfl,Option.some.inj ((last L R).symm.trans a)⟩

def snoc (t : Table.{u} L) (x : Entry R) : Table (L ++ [R]) :=
  fun {i _} a => if h : i < L.length then t (old h a) else (newest h a).2 ▸ x

@[simp] theorem snoc_keep (t : Table.{u} L) (x : Entry R) (a : L[i]? = some Q) :
    snoc (@t) x (keep R a) = t a := by
  unfold snoc
  rw [dite_eq_left (List.getElem?_eq_some_iff.mp a).choose]

@[simp] theorem snoc_last (t : Table.{u} L) (x : Entry R) :
    snoc (@t) x (last L R) = x := by
  unfold snoc
  rw [dite_eq_right (Nat.lt_irrefl _)]

theorem snoc_extends (t : Table.{u} L) (x : Entry R) : Extends (@t) (snoc (@t) x) :=
  fun a => ⟨keep R a,snoc_keep (@t) x a⟩

def init (s : Table.{u} (L ++ [R])) : Table.{u} L :=
  fun a => s (keep R a)

theorem init_extends (s : Table.{u} (L ++ [R])) : Extends (init (@s)) (@s) :=
  fun a => ⟨keep R a,rfl⟩

@[simp] theorem init_snoc (t : Table.{u} L) (x : Entry R) :
    @init L R (snoc (@t) x) = @t := by
  funext i Q a
  exact snoc_keep (@t) x a

end Table

/-- Use an entry by equality, without transporting the map or its sections
between the two presentations of the lookup proof. -/
theorem Named.fromEntry (a : L[i]? = some R) {o : Entry.{u} R} (h : t a = o)
    {ρ : PSub sig R.n n} {σ : TSub sig n R.m m} {g : Hom X o.space}
    (p : Goes o.args e ρ g) (v : ∀ j, Eval (@t) e (σ j) ((o.args.vars j).pull g)) :
    Named (@t) e (.symbol i ρ σ) (o.atMap i g) := by
  subst o
  exact .symbol a p v

mutual

theorem Named.weaken {n m : Nat} {B : Stage n} {X : Double.{u}} {e : Env B m X}
    {A T} (x : Named (@t) e A T) (h : Table.Extends (@t) (@t')) :
    Named (@t') e A T :=
  match x with
  | .unit => .unit
  | .symbol a p v => (h a).elim fun b w => Named.fromEntry b w p (fun j => (v j).weaken h)
  | .path a l r => .path (a.weaken h) (l.weaken h) (r.weaken h)
  | .pi a b => .pi (a.weaken h) (b.weaken h)
  | .sigma a b => .sigma (a.weaken h) (b.weaken h)
  | .ext i a v => .ext i (a.weaken h) (v.weaken h)
termination_by structural x

theorem Eval.weaken {n m : Nat} {B : Stage n} {X : Double.{u}} {e : Env B m X}
    {a v} (x : Eval (@t) e a v) (h : Table.Extends (@t) (@t')) :
    Eval (@t') e a v :=
  match x with
  | .var e i => .var e i
  | .unit e => .unit e
  | .refl z => .refl (z.weaken h)
  | .elim f z b l => .elim (f.weaken h) (z.weaken h) (b.weaken h) (l.weaken h)
  | .lam b => .lam (b.weaken h)
  | .app f z => .app (f.weaken h) (z.weaken h)
  | .pair a b => .pair (a.weaken h) (b.weaken h)
  | .fst z => .fst (z.weaken h)
  | .snd z => .snd (z.weaken h)
  | .extLam i b a => .extLam i b (a.weaken h)
  | .eval i u d f => .eval i u d (f.weaken h)
  | .void e w T => .void e w T
  | .glue b l r => .glue b (l.weaken h) (r.weaken h)
termination_by structural x

end

theorem Built.weaken {Γ} (x : Built (@t) B Γ e) (h : Table.Extends (@t) (@t')) :
    Built (@t') B Γ e := by
  induction x with
  | nil => exact .nil
  | snoc _ d ih => exact .snoc ih (d.weaken h)

theorem Legal.weaken {Γ} (x : Legal (@t) Γ e) (h : Table.Extends (@t) (@t')) :
    Legal (@t') Γ e := fun i => (x i).weaken h

theorem Admissible.empty : Admissible Table.empty.{u} := by
  intro i R a
  simp at a

theorem Admissible.append (h : Admissible (@t)) (x : Entry.{u} R)
    (s : Built (@t) (arityBase theory.bare R) R.tel x.args) :
    Admissible (Table.snoc (@t) x) := by
  intro i Q a
  change Built (Table.snoc (@t) x) (arityBase theory.bare Q) Q.tel (Table.snoc (@t) x a).args
  have g : Table.Extends (@t) (Table.snoc (@t) x) := Table.snoc_extends (@t) x
  by_cases k : i < L.length
  · have b := Table.old k a
    have p : Table.snoc (@t) x a = t b := Table.snoc_keep (@t) x b
    rw [p]
    exact (h b).weaken (@g)
  · obtain ⟨rfl,rfl⟩ := Table.newest k a
    rw [Table.snoc_last]
    exact s.weaken (@g)

variable {args : Env (arityBase theory.bare R) R.m X}

def Built.entry (s : Built (@t) (arityBase theory.bare R) R.tel args) (v : TypeOver X) :
    Entry.{u} R := ⟨X,args,s.joint,v⟩

theorem Admissible.snoc (h : Admissible (@t))
    (s : Built (@t) (arityBase theory.bare R) R.tel args) (v : TypeOver X) :
    Admissible (Table.snoc (@t) (s.entry v)) := h.append (s.entry v) s

end
end RSTT.Simplicial.Split.Open
