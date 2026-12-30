import Simplicial.Nerve

/-!
# The skeleton of finite pointed sets

Object n has underlying set {0,…,n} with basepoint 0. The typed maps are
kept separate from the single morphism type required by 'Cat'. All arrows
preserving the basepoint are allowed.
-/

namespace RSTT.Simplicial.Transfer.FinStar

abbrev V (n : Nat) := Fin (n + 1)

structure Based (n m : Nat) where
  act : V n → V m
  fixed : act 0 = 0

namespace Based
variable {n m k l : Nat}

@[ext] theorem ext {f g : Based n m} (e : ∀ i, f.act i = g.act i) : f = g := by
  have h := funext e
  cases f
  cases g
  cases h
  rfl

def id (n : Nat) : Based n n := ⟨fun i => i, rfl⟩

def seq (f : Based n m) (g : Based m k) : Based n k :=
  ⟨fun i => g.act (f.act i), by rw [f.fixed, g.fixed]⟩

theorem left (f : Based n m) : (id n).seq f = f := rfl

theorem right (f : Based n m) : f.seq (id m) = f := rfl

theorem assoc (f : Based n m) (g : Based m k) (h : Based k l) :
    (f.seq g).seq h = f.seq (g.seq h) := rfl

/-- Name an element by a pointed map out of the free one-generator object. -/
def name (x : V m) : Based 1 m := ⟨fun i => if i = 0 then 0 else x, rfl⟩

theorem read_name (x : V m) : (name x).act 1 = x := rfl

theorem name_read (f : Based 1 m) : name (f.act 1) = f := by
  apply ext
  intro i
  rcases ((show ∀ j : V 1, j = 0 ∨ j = 1 by decide) i) with rfl | rfl
  · exact f.fixed.symm
  · rfl

theorem name_one : name (1 : V 1) = id 1 := name_read (id 1)

theorem natural (f : Based n m) (x : V n) : (name x).seq f = name (f.act x) :=
  (name_read ((name x).seq f)).symm

end Based

/-- All arrows, with their source and target. -/
structure Mor where
  src : Nat
  tgt : Nat
  map : Based src tgt

namespace Mor

def id (n : Nat) : Mor := ⟨n,n,.id n⟩

/-- Use the zero map as the unused value on noncomposable pairs. -/
def seq (f g : Mor) : Mor :=
  ⟨f.src, g.tgt, if h : f.tgt = g.src then
    f.map.seq (h.symm ▸ g.map)
  else ⟨fun _ => 0, rfl⟩⟩

theorem of_seq {n m k : Nat} (f : Based n m) (g : Based m k) :
    seq ⟨n,m,f⟩ ⟨m,k,g⟩ = ⟨n,k,f.seq g⟩ := by
  unfold seq
  rw [dite_eq_left rfl]

theorem left (f : Mor) : seq (id f.src) f = f := by
  cases f
  exact of_seq (.id _) _

theorem right (f : Mor) : seq f (id f.tgt) = f := by
  cases f
  exact of_seq _ (.id _)

theorem assoc (f g h : Mor) (a : f.tgt = g.src) (b : g.tgt = h.src) :
    seq (seq f g) h = seq f (seq g h) := by
  cases f
  cases g
  cases h
  cases a
  cases b
  rw [of_seq, of_seq, of_seq, of_seq]
  rfl

end Mor

abbrev C : Cat where
  Obj := Nat
  Mor := Mor
  src := Mor.src
  tgt := Mor.tgt
  id := Mor.id
  seq := Mor.seq
  src_id _ := rfl
  tgt_id _ := rfl
  left := Mor.left
  right := Mor.right
  first _ _ _ := rfl
  last _ _ _ := rfl
  assoc := Mor.assoc

abbrev nerve := C.nerve

/-- The transposition exchanging the two non-basepoints. -/
def swap : Based 2 2 := ⟨fun i => if i = 0 then 0 else if i = 1 then 2 else 1, rfl⟩

/-- The two inert projections. -/
def rho₁ : Based 2 1 := ⟨fun i => if i = 1 then 1 else 0, rfl⟩
def rho₂ : Based 2 1 := ⟨fun i => if i = 2 then 1 else 0, rfl⟩

/-- The active fold. -/
def fold : Based 2 1 := ⟨fun i => if i = 0 then 0 else 1, rfl⟩

theorem swap_swap : swap.seq swap = .id 2 := Based.ext (by decide)

theorem swap_first : swap.seq rho₁ = rho₂ := Based.ext (by decide)

theorem swap_second : swap.seq rho₂ = rho₁ := Based.ext (by decide)

theorem swap_fold : swap.seq fold = fold := Based.ext (by decide)

theorem swap_moves : swap ≠ .id 2 :=
  fun h => (show (2 : V 2) ≠ 1 by decide) (congrArg (fun f => f.act 1) h)

theorem fold_merges : fold.act 1 = fold.act 2 := rfl

end RSTT.Simplicial.Transfer.FinStar
