import LICSModes.Mode

/-!
An elementary model on finite families. A valid function is represented
by its complete graph in domain order. Checking the canonical graph in
the enumeration allows even repeated entries in the domain. This gives
an extensional model of dependent products without any choice principle.
-/
namespace RSTT.LICS.Finite
inductive Val where
  | nil
  | bit (b : Bool)
  | pair (x y : Val)
  | mark (μ : Mode) (x : Val)
  deriving DecidableEq

namespace Val

def enum : List Val → Val
  | [] => nil
  | a :: l => pair a (enum l)

def elts : Val → List Val
  | .pair a l => a :: elts l
  | _ => []

@[simp] theorem elts_enum (l : List Val) : (enum l).elts = l := by
  induction l <;> simp_all [enum,elts]

def first : Val → Val
  | pair x _ => x
  | _ => nil

def second : Val → Val
  | pair _ y => y
  | _ => nil

def unmark : Val → Val
  | mark _ v => v
  | _ => nil

def lookup : Val → Val → Val
  | pair p ps, x => if p.first = x then p.second else lookup ps x
  | _, _ => nil

def table (g : Val → Val) : List Val → Val
  | [] => nil
  | x :: xs => pair (pair x (g x)) (table g xs)

theorem lookup_table (g : Val → Val) {x : Val} {xs} (hx : x ∈ xs) :
    (table g xs).lookup x = g x := by
  induction xs with
  | nil => cases hx
  | cons a l ih =>
    change (if a = x then g a else (table g l).lookup x) = g x
    by_cases h : a = x
    · rw [ite_eq_left h,h]
    · rw [ite_eq_right h]; exact ih ((List.mem_cons.mp hx).resolve_left (Ne.symm h))

theorem table_congr {g k : Val → Val} {xs : List Val}
    (h : ∀ x ∈ xs, g x = k x) : table g xs = table k xs := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    simp only [table,h a List.mem_cons_self,ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

def rawGraphs (B : Val → Val) : List Val → List Val
  | [] => [nil]
  | x :: xs => (B x).elts.flatMap fun y =>
      (rawGraphs B xs).map (pair (pair x y))

def pi (A : Val) (B : Val → Val) : Val :=
  enum ((rawGraphs B A.elts).filter fun g => decide (table g.lookup A.elts = g))

theorem table_raw {g B : Val → Val} {xs : List Val}
    (h : ∀ x ∈ xs, g x ∈ (B x).elts) : table g xs ∈ rawGraphs B xs := by
  induction xs with
  | nil => exact List.mem_cons_self
  | cons a l ih =>
    exact List.mem_flatMap.mpr ⟨g a, h a List.mem_cons_self, List.mem_map.mpr
      ⟨_,ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), rfl⟩⟩

theorem table_pi {g B : Val → Val} {A}
    (h : ∀ x ∈ elts A, g x ∈ (B x).elts) : table g A.elts ∈ (pi A B).elts := by
  rw [pi,elts_enum]
  exact List.mem_filter.mpr ⟨table_raw h,
    decide_eq_true (table_congr fun _ hx => lookup_table g hx)⟩

theorem lookup_raw {g x B xs} (hg : g ∈ rawGraphs B xs) (hx : x ∈ xs) :
    lookup g x ∈ (B x).elts := by
  induction xs generalizing g with
  | nil => cases hx
  | cons a l ih =>
    obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp hg
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    change (if a = x then y else v.lookup x) ∈ (B x).elts
    by_cases h : a = x
    · rw [ite_eq_left h,← h]; exact hy
    · rw [ite_eq_right h]; exact ih hv ((List.mem_cons.mp hx).resolve_left (Ne.symm h))

theorem lookup_pi {A g B x} (hg : g ∈ (pi A B).elts) (hx : x ∈ A.elts) :
    lookup g x ∈ (B x).elts := by
  rw [pi,elts_enum] at hg
  exact lookup_raw (List.mem_filter.mp hg).1 hx

theorem eta_pi {A g B} (hg : g ∈ (pi A B).elts) : table g.lookup A.elts = g := by
  rw [pi,elts_enum] at hg
  exact of_decide_eq_true (List.mem_filter.mp hg).2

theorem pi_congr {A C : Val} {B D : Val → Val} (ha : A = C)
    (hb : ∀ x ∈ A.elts, B x = D x) : pi A B = pi C D := by
  subst C
  have aux : ∀ l : List Val, (∀ x ∈ l, B x = D x) → rawGraphs B l = rawGraphs D l := by
    intro l h
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [rawGraphs,rawGraphs,h a List.mem_cons_self,ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
  unfold pi; rw [aux _ hb]

def sigma (A : Val) (B : Val → Val) : Val :=
  enum (A.elts.flatMap fun x => (B x).elts.map (pair x))

theorem sigma_mem {A p B} : p ∈ (sigma A B).elts ↔
    p.first ∈ A.elts ∧ p.second ∈ (B p.first).elts ∧ pair p.first p.second = p := by
  rw [sigma,elts_enum,List.mem_flatMap]
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact ⟨hx,hy,rfl⟩
  · rintro ⟨hx,hy,h⟩
    exact ⟨_,hx,List.mem_map.mpr ⟨_,hy,h⟩⟩

theorem sigma_congr {A C : Val} {B D : Val → Val} (ha : A = C)
    (hb : ∀ x ∈ A.elts, B x = D x) : sigma A B = sigma C D := by
  subst C
  unfold sigma
  apply congrArg enum
  generalize A.elts = l at *
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.flatMap_cons,hb a List.mem_cons_self,
      ih (fun x hx => hb x (List.mem_cons_of_mem _ hx))]

def modal (μ : Mode) (A : Val) := enum (A.elts.map (mark μ))
theorem modal_mem {μ A p} : p ∈ (modal μ A).elts ↔ ∃ x ∈ A.elts, mark μ x = p := by
  rw [modal,elts_enum,List.mem_map]

def path (x y : Val) := enum (if x = y then [nil] else [])
theorem path_mem {x y p} : p ∈ (path x y).elts ↔ x = y ∧ p = nil := by
  by_cases h : x = y <;> simp [path,h]

end Val
end RSTT.LICS.Finite
