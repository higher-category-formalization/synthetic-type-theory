import FamilyTransfer.FinStar.Transport
import ModalFin.Examples

/-!
# What the ordinary nerve sees in the classifying diagram

The functor into the concrete category of all finite pointed sets is
fully faithful and essentially surjective. Its map from the vertically
constant nerve still misses vertical simplices in the classifying diagram.
-/

namespace RSTT.Simplicial.Transfer.FinStar.Bridge
open NerveYoneda

abbrev allSets := ModalFin.decode.{0}.finStar

abbrev standard (n : Nat) : allSets.Obj :=
  ⟨ModalFin.Examples.standard n, ModalFin.Examples.finite n⟩

variable {n m : Nat}

/-- A fully faithful comparison on the actual typed homs of the ordinary nerve. -/
def fullFaithful (n m : Nat) :
    ModalFin.Iso (Between C n m) (allSets.Hom (standard n) (standard m)) where
  toFun f := ⟨(unpack f).act, (unpack f).fixed⟩
  invFun f := pack ⟨f.val, f.property⟩
  left := pack_unpack
  right _ := rfl

theorem preserves_id (n : Nat) :
    (fullFaithful n n).toFun (Between.id (C := C) n) = allSets.one (standard n) := rfl

theorem preserves_seq {k : Nat} (f : Between C n m) (g : Between C m k) :
    allSets.seq ((fullFaithful n m).toFun f) ((fullFaithful m k).toFun g) =
      (fullFaithful n k).toFun (f.seq g) :=
  Subtype.ext (congrArg Based.act (unpack_seq f g).symm)

theorem transport (f : Based n m) (x : V n) :
    move f x = ((fullFaithful n m).toFun (pack f)).val x := move_eq f x

/-- Move the chosen basepoint to coordinate zero after finite enumeration. -/
def transpose (p : V n) (i : V n) : V n := if i = 0 then p else if i = p then 0 else i

theorem transpose_twice (p i : V n) : transpose p (transpose p i) = i := by
  by_cases h : i = 0
  · subst i
    by_cases e : p = 0 <;> simp [transpose, e]
  by_cases e : i = p
  · subst p
    simp [transpose, h]
  · simp [transpose, h, e]

def shift (p : V n) : ModalFin.Iso (V n) (V n) :=
  ⟨transpose p, transpose p, transpose_twice p, transpose_twice p⟩

theorem enumeration (A : Type) (a : A) (h : ModalFin.FiniteSet A) :
    ∃ n, ∃ e : ModalFin.Iso (V n) A, e.toFun 0 = a := by
  obtain ⟨k,⟨e⟩⟩ := h
  cases k with
  | zero => exact Fin.elim0 (e.invFun a)
  | succ n =>
    exact ⟨n, (shift (e.invFun a)).thenIso e, e.right a⟩

theorem essentiallySurjective (A : allSets.Obj) :
    ∃ n, ∃ f : allSets.Hom (standard n) A,
      Nonempty (ModalFin.Cat.Inverse (C := allSets) f) := by
  obtain ⟨n,e,h⟩ := enumeration A.val.1 A.val.2 A.property
  let g : allSets.Hom A (standard n) :=
    ⟨e.invFun, (congrArg e.invFun h.symm).trans (e.left _)⟩
  exact ⟨n, ⟨e.toFun,h⟩,
    ⟨⟨g, Subtype.ext (funext e.left), Subtype.ext (funext e.right)⟩⟩⟩

/-- Restriction in both directions, using the same ordinary nerve as above. -/
abbrev ordinary : ModalFin.Ctx where
  cell i := C.object.level i.h i.v
  res f := C.object.pull ⟨f.h.atV,f.h.mono⟩ ⟨f.v.atV,f.v.mono⟩
  id_res _ := rfl
  comp_res _ _ _ := rfl

def grid (i : ModalFin.Stage) (s : C.String i.h) : allSets.Grid i where
  obj a := standard (s.obj a.1)
  map a b p := (fullFaithful _ _).toFun (edge s p)
  unit a := by rw [edge_id, preserves_id]
  mul a b c p q := by rw [preserves_seq, edge_seq]

def inclusion : ModalFin.Ctx.Sub ordinary allSets.nerve where
  app := grid
  natural _ _ := rfl

theorem horizontal_transport (i : ModalFin.Stage) (s : C.String i.h)
    (a b : ModalFin.Index i) (p : a.1 ≤ b.1) (x : V (s.obj a.1)) :
    ((inclusion.app i s).map a b p).val x = move (unpack (edge s p)) x :=
  (move_eq _ _).symm

/-- The horizontal fold in the selected diagram computes the §8 transport. -/
theorem fold_transport (x : V 2) :
    ((ModalFin.decode.readGrid.app _
      ⟨ModalFin.Examples.foldGrid, ModalFin.Examples.fold_allowed⟩).map
      (0,0) (1,0) (by decide)).val x = move fold x :=
  (transport fold x).symm

/-- The vertical loop acts by the same transposition as an ordinary arrow. -/
theorem loop_transport (x : V 2) :
    (ModalFin.Examples.loop.map (0,0) (0,1) (Fin.le_refl _)).val x = move swap x :=
  (transport swap x).symm

theorem vertical_missing (s : ordinary.cell ⟨0,1⟩) :
    ModalFin.Examples.loop ≠ inclusion.app ⟨0,1⟩ s :=
  ModalFin.Examples.swap_nondegenerate (grid ⟨0,0⟩ s)

end RSTT.Simplicial.Transfer.FinStar.Bridge
