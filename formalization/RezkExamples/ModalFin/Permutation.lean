import ModalFin.Examples

/-! The symmetric groups in the flat classifying diagram of finite pointed sets. -/

namespace ModalFin.Symmetry

open Stage

/-- The skeleton uses the same homs and composition as the full finite
pointed category. Its arity n has n non-basepoints. -/
abbrev shape (n : Nat) : decode.{0}.finStar.Obj :=
  ⟨Examples.standard n, Examples.finite n⟩

abbrev skeleton : Cat.{0,0} where
  Obj := Nat
  Hom n m := decode.finStar.Hom (shape n) (shape m)
  one _ := decode.finStar.one _
  seq f g := decode.finStar.seq f g
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl

abbrev Perm (n : Nat) := Iso (Fin n) (Fin n)

variable {n m k : Nat}

theorem perm_ext {s t : Perm n} (h : ∀ i, s.toFun i = t.toFun i) : s = t := by
  have a := funext h
  have b : s.invFun = t.invFun := by
    funext i
    rw [← s.left (t.invFun i), h, t.right]
  cases s
  cases t
  cases a
  cases b
  rfl

def extend (s : Perm n) : skeleton.Hom n n :=
  ⟨Fin.cases (motive := fun _ => V n) 0 (fun i => (s.toFun i).succ), rfl⟩

theorem extend_at (s : Perm n) (i : Fin n) :
    (extend s).val i.succ = (s.toFun i).succ := by simp [extend]

theorem extend_injective {s t : Perm n} (e : extend s = extend t) : s = t := by
  apply perm_ext
  intro i
  have h := congrArg (fun f : skeleton.Hom n n => f.val i.succ) e
  rw [extend_at, extend_at] at h
  exact Fin.succ_inj.mp h

theorem extend_id (n : Nat) : extend (n := n) (Iso.refl _) = skeleton.one n := by
  apply Subtype.ext
  funext i
  cases i using Fin.cases
  · rfl
  · exact extend_at _ _

theorem extend_mul (s t : Perm n) :
    extend (s.thenIso t) = skeleton.seq (extend s) (extend t) := by
  apply Subtype.ext
  funext i
  cases i using Fin.cases
  · rfl
  · rename_i j
    change (extend _).val j.succ = (extend t).val ((extend s).val j.succ)
    rw [extend_at, extend_at, extend_at]
    rfl

theorem cancel (s : Perm n) : s.thenIso s.symm = Iso.refl _ :=
  perm_ext s.left

theorem rev_cancel (s : Perm n) : s.symm.thenIso s = Iso.refl _ :=
  perm_ext s.right

/-- A concrete automorphism includes its inverse, making restriction
to the complement of the basepoint computational. -/
structure Aut (n : Nat) where
  forward : skeleton.Hom n n
  inverse : Cat.Inverse (C := skeleton) forward

theorem Aut.ext {a b : Aut n} (e : a.forward = b.forward) : a = b := by
  have eb : a.inverse.back = b.inverse.back := by
    calc
      _ = skeleton.seq a.inverse.back (skeleton.seq b.forward b.inverse.back) := by
        rw [b.inverse.left]
        rfl
      _ = skeleton.seq a.inverse.back (skeleton.seq a.forward b.inverse.back) :=
        congrArg (fun f => skeleton.seq a.inverse.back (skeleton.seq f b.inverse.back)) e.symm
      _ = _ := by rw [← skeleton.assoc, a.inverse.right, skeleton.left]
  rcases a with ⟨_, ⟨_, _, _⟩⟩
  rcases b with ⟨_, ⟨_, _, _⟩⟩
  cases e
  cases eb
  rfl

def act (s : Perm n) : Aut n where
  forward := extend s
  inverse := ⟨extend s.symm, by rw [← extend_mul, cancel, extend_id],
    by rw [← extend_mul, rev_cancel, extend_id]⟩

theorem Aut.back_forward (a : Aut n) (i : V n) :
    a.inverse.back.val (a.forward.val i) = i :=
  congrArg (fun f : skeleton.Hom n n => f.val i) a.inverse.left

theorem Aut.forward_back (a : Aut n) (i : V n) :
    a.forward.val (a.inverse.back.val i) = i :=
  congrArg (fun f : skeleton.Hom n n => f.val i) a.inverse.right

theorem Aut.nonzero (a : Aut n) (i : Fin n) : a.forward.val i.succ ≠ 0 := by
  intro e
  have h := a.back_forward i.succ
  rw [e] at h
  exact (Fin.succ_ne_zero i) (h.symm.trans a.inverse.back.property)

theorem Aut.back_nonzero (a : Aut n) (i : Fin n) : a.inverse.back.val i.succ ≠ 0 := by
  intro e
  have h := a.forward_back i.succ
  rw [e] at h
  exact (Fin.succ_ne_zero i) (h.symm.trans a.forward.property)

def Aut.perm (a : Aut n) : Perm n where
  toFun i := Fin.pred _ (a.nonzero i)
  invFun i := Fin.pred _ (a.back_nonzero i)
  left i := by
    apply Fin.succ_inj.mp
    rw [Fin.succ_pred, Fin.succ_pred, a.back_forward]
  right i := by
    apply Fin.succ_inj.mp
    rw [Fin.succ_pred, Fin.succ_pred, a.forward_back]

theorem extend_perm (a : Aut n) : extend a.perm = a.forward := by
  apply Subtype.ext
  funext i
  cases i using Fin.cases
  · exact a.forward.property.symm
  · rename_i j
    rw [extend_at]
    exact Fin.succ_pred _ (a.nonzero j)

def automorphisms (n : Nat) : Iso (Perm n) (Aut n) where
  toFun := act
  invFun := Aut.perm
  left s := extend_injective (extend_perm (act s))
  right a := Aut.ext (extend_perm a)

/-- Composition of based automorphisms in diagrammatic order. -/
def Aut.thenAut (a b : Aut n) : Aut n where
  forward := skeleton.seq a.forward b.forward
  inverse :=
    { back := skeleton.seq b.inverse.back a.inverse.back
      left := by rw [skeleton.assoc, ← skeleton.assoc b.forward, b.inverse.left,
          skeleton.left, a.inverse.left]
      right := by rw [skeleton.assoc, ← skeleton.assoc a.inverse.back, a.inverse.right,
          skeleton.left, b.inverse.right] }

def Aut.one (n : Nat) : Aut n := ⟨skeleton.one n, skeleton.one n, rfl, rfl⟩

def Aut.inv (a : Aut n) : Aut n :=
  ⟨a.inverse.back, a.forward, a.inverse.right, a.inverse.left⟩

theorem act_one (n : Nat) : act (n := n) (Iso.refl _) = Aut.one n :=
  Aut.ext (extend_id n)

theorem act_mul (s t : Perm n) : act (s.thenIso t) = (act s).thenAut (act t) :=
  Aut.ext (extend_mul _ _)

theorem act_inv (s : Perm n) : act s.symm = (act s).inv := Aut.ext rfl

private def swapZero (a b : V m) : V m := if b = 0 then a else if b = a then 0 else b

private theorem swapZero_twice (a b : V m) : swapZero a (swapZero a b) = b := by
  by_cases h : b = 0
  · subst b
    by_cases e : a = 0 <;> simp [swapZero, e]
  · by_cases e : b = a
    · subst b
      simp [swapZero, h]
    · simp [swapZero, h, e]

private theorem card_le (f : Fin n → Fin m) (h : Function.Injective f) : n ≤ m := by
  induction n generalizing m with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases m with
    | zero => exact Fin.elim0 (f 0)
    | succ m =>
      let g := fun x => swapZero (f 0) (f x)
      have hg : Function.Injective g := by
        intro x y e
        apply h
        rw [← swapZero_twice (f 0) (f x), ← swapZero_twice (f 0) (f y)]
        exact congrArg (swapZero (f 0)) e
      have e : g 0 = 0 := by
        by_cases eq : f 0 = 0 <;> simp [g, swapZero, eq]
      have hne (i : Fin n) : g i.succ ≠ 0 :=
        fun a => (Fin.succ_ne_zero i) (hg (a.trans e.symm))
      apply Nat.succ_le_succ
      refine ih (fun i => Fin.pred (g i.succ) (hne i)) ?_
      intro i j eq
      have a := congrArg Fin.succ eq
      simp only [Fin.succ_pred] at a
      exact Fin.succ_inj.mp (hg a)

theorem same_arity {f : skeleton.Hom n m} (inv : Cat.Inverse (C := skeleton) f) : n = m := by
  have nm : n + 1 ≤ m + 1 := by
    apply card_le f.val
    intro x y e
    have a (i) := congrArg (fun t : skeleton.Hom n n => t.val i) inv.left
    exact (a x).symm.trans ((congrArg inv.back.val e).trans (a y))
  have mn : m + 1 ≤ n + 1 := by
    apply card_le inv.back.val
    intro x y e
    have a (i) := congrArg (fun t : skeleton.Hom m m => t.val i) inv.right
    exact (a x).symm.trans ((congrArg f.val e).trans (a y))
  omega

end ModalFin.Symmetry
