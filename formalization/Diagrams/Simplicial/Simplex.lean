import Simplicial.Table
import Foundation.RSTT.Simplicial.Comparison

/-!
# Recovering the simplex and its subobjects

An ordinal map selects a point of the actual Foundation shape. The
inverse reads the augmented coordinates of an arbitrary semantic point.
A face amounts to omission of its index from the image of the map.
-/
namespace RSTT.Simplicial.Transfer
open RSTT.Interpretation Table

variable {m n d : Nat}

namespace Simplex

private def value : Value n → Fin (n+2)
  | .atom x => x
  | _ => 0

abbrev PointOf (d n : Nat) := {x : Value n // (chain n).Contains (simplex d) x}

private abbrev z : Point sig 1 := .var 0

def entries (x : PointOf d n) (j : Fin (d+2)) : Fin (n+2) :=
  value ((chain n).eval (fun _ => x.val) (augmented d z j))

theorem atom (x : PointOf d n) (j : Fin (d+2)) :
    (chain n).eval (fun _ => x.val) (augmented d z j) = .atom (entries x j) := by
  have s : (chain n).Assigns (CubeCtx.single (power d)) (fun _ => x.val) := fun _ => x.property.1
  obtain ⟨y, e, _⟩ := (s.typed (augmented_typed d (.var 0) j)).atom_exists
  unfold entries z
  rw [e]
  rfl

theorem entries_zero (x : PointOf d n) : entries x 0 = 0 := rfl

private theorem coords_last {k : Nat} (d : Nat) (t : Point sig k) :
    coords d t (Fin.last d) = one := by
  match d with
  | 0 | 1 => rfl
  | d+2 => exact coords_last (d+1) t.fst

theorem entries_last (x : PointOf d n) : entries x (Fin.last (d+1)) = Fin.last (n+1) := by
  change value ((chain n).eval (fun _ => x.val) (coords d z (Fin.last d))) = _
  rw [coords_last]
  rfl

theorem entries_mono (x : PointOf d n) (j : Fin (d+1)) :
    entries x j.castSucc ≤ entries x j.succ := by
  let a := Shape.Inclusion.refl (T := theory) (simplex d)
  have h := simplexAdjacent d (t := z) (Typed.var (Ξ := CubeCtx.single (power d)) 0)
    (by rw [Shape.atPoint_var]; exact a.proof) j
  have l := (chain_models n).sound (ρ := fun _ => x.val) h (fun _ => x.property.1)
    (by intro p hp; cases List.mem_singleton.mp hp; exact x.property.2)
  rw [test, atom, atom] at l
  exact l

def decode (x : PointOf d n) : Arrow n d := read (entries x) (entries_mono x)

def encode (a : Arrow n d) : PointOf d n :=
  ⟨Chain.tuple (write a), Chain.tuple_simplex _ (write_zero a) (write_last a) (write_mono a)⟩

theorem entries_encode (a : Arrow n d) (j : Fin (d+2)) : entries (encode a) j = write a j :=
  Val.atom.inj ((atom (encode a) j).symm.trans
    (Chain.eval_augmented _ (write_zero a) (write_last a) j))

theorem encode_inj {a b : Arrow n d} (e : encode a = encode b) : a = b :=
  write_inj fun j => (entries_encode a j).symm.trans
    ((congrArg (fun p => entries p j) e).trans (entries_encode b j))

private theorem ext_coords {d : Nat} {ρ σ : (chain n).Env 1} {t : Point sig 1}
    (a : (chain n).Sorted (power d) ((chain n).eval ρ t))
    (b : (chain n).Sorted (power d) ((chain n).eval σ t))
    (e : ∀ j, (chain n).eval ρ (coords d t j) = (chain n).eval σ (coords d t j)) :
    (chain n).eval ρ t = (chain n).eval σ t := by
  match d with
  | 0 =>
    generalize (chain n).eval ρ t = x at a ⊢
    generalize (chain n).eval σ t = y at b ⊢
    cases a; cases b; rfl
  | 1 => exact e 0
  | d+2 =>
    have p : ((chain n).eval ρ t).fst = ((chain n).eval σ t).fst :=
      ext_coords (d := d+1) (ρ := ρ) (σ := σ) (t := t.fst)
        a.projections.1 b.projections.1 (fun j => e j.succ)
    have q : ((chain n).eval ρ t).snd = ((chain n).eval σ t).snd := e 0
    generalize (chain n).eval ρ t = x at a p q ⊢
    generalize (chain n).eval σ t = y at b p q ⊢
    cases a; cases b
    exact congr (congrArg Val.pair p) q

theorem entries_inj {x y : PointOf d n} (e : ∀ j, entries x j = entries y j) : x = y := by
  apply Subtype.ext
  exact ext_coords (ρ := fun _ => x.val) (σ := fun _ => y.val) (t := z)
    (d := d) x.property.1 y.property.1 (fun i => (atom x i.succ).trans
      ((congrArg Val.atom (e i.succ)).trans (atom y i.succ).symm))

theorem encode_decode (x : PointOf d n) : encode (decode x) = x :=
  entries_inj fun j => (entries_encode _ _).trans
    (write_read _ (entries_zero x) (entries_last x) (entries_mono x) j)

theorem decode_encode (a : Arrow n d) : decode (encode a) = a :=
  encode_inj (encode_decode _)

theorem encode_nat (a : Arrow n d) (f : Arrow m n) :
    encode (a.comp f) = ⟨shift f (encode a).val, shift_contains f (encode a).property⟩ := by
  apply entries_inj
  intro j
  rw [entries_encode, ← write_comp]
  change _ = value ((chain m).eval (fun _ => shift f (encode a).val) (augmented d z j))
  have e := shift_eval f (fun _ => (encode a).val) (augmented d z j)
  rw [atom, entries_encode] at e
  rw [← e]
  rfl

theorem decode_nat (x : PointOf d n) (f : Arrow m n) :
    decode (d := d) (n := m) ⟨shift f x.val, shift_contains f x.property⟩ = (decode x).comp f := by
  apply encode_inj
  rw [encode_decode, encode_nat, encode_decode]

def iso (d : Nat) : Iso (standard d) (shape (simplex d)) where
  toMap := ⟨encode, fun f a => encode_nat a f⟩
  inv := ⟨decode, fun f x => decode_nat x f⟩
  left := decode_encode
  right := encode_decode

end Simplex
end RSTT.Simplicial.Transfer
