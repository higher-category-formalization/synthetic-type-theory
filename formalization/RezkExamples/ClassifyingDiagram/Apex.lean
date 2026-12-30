import ModalFin.Mapping

/-!
# Adjoining a constant first column to a grid

An augmented grid with constant column a consists of an ordinary grid D
and one arrow from a to the bottom left entry of D. This description is
valid also when the columns contain nonidentity vertical isomorphisms.
-/
namespace RSTT.ClassifyingDiagram.Apex
open ModalFin ModalFin.Stage
universe u v

variable {C : Cat.{u,v}} {m n : Nat} {a : C.Obj}

def skip (m : Nat) : ModalFin.Ord m (m+1) :=
  ⟨Fin.succ, fun p => Fin.succ_le_succ_iff.mpr p⟩

abbrev Gr (C : Cat.{u,v}) (m n : Nat) := C.Grid ⟨m,n⟩

def based (C : Cat.{u,v}) (a : C.Obj) (m n : Nat) :=
  {E : Gr C (m+1) n //
    E.pull (vertex ⟨m+1,n⟩ 0) = Cat.Grid.constant _ a}

def tail (E : based C a m n) : Gr C m n :=
  E.val.pull ⟨skip m,.id n⟩

theorem left (E : based C a m n) (r : V n) : E.val.obj (0,r) = a :=
  congrArg (fun G : Gr C 0 n => G.obj (0,r)) E.property

def initial (E : based C a m n) : C.Hom a ((tail E).obj (0,0)) :=
  cast (congrArg (fun x => C.Hom x ((tail E).obj (0,0))) (left E 0))
    (E.val.map (0,0) ((0 : V m).succ,0) (Fin.zero_le _))

def obj (a : C.Obj) (D : Gr C m n) (r : V n) : V (m+1) → C.Obj :=
  Fin.cases a (fun i => D.obj (i,r))

def arrow (D : Gr C m n) (f : C.Hom a (D.obj (0,0))) (r s : V n)
    (i j : V (m+1)) (h : i ≤ j) : C.Hom (obj a D r i) (obj a D s j) := by
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact C.one a
    | succ j => exact C.seq f (D.map (0,0) (j,s) (Fin.zero_le _))
  | succ i =>
    cases j using Fin.cases with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ j => exact D.map (i,r) (j,s) (Fin.succ_le_succ_iff.mp h)

def cone (D : Gr C m n) (f : C.Hom a (D.obj (0,0))) : Gr C (m+1) n where
  obj x := obj a D x.2 x.1
  map x y p := arrow D f x.2 y.2 x.1 y.1 p
  unit := by
    rintro ⟨i,r⟩
    change V (m+1) at i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact D.unit (i,r)
  mul := by
    rintro ⟨i,r⟩ ⟨j,s⟩ ⟨k,t⟩ p q
    change V (m+1) at i j k
    change i ≤ j at p
    change j ≤ k at q
    cases i using Fin.cases <;> cases j using Fin.cases <;> cases k using Fin.cases
    · exact C.left _
    · exact C.left _
    · exact False.elim (Nat.not_succ_le_zero _ q)
    · rename_i j k
      exact (C.assoc f (D.map (0,0) (j,s) (Fin.zero_le _))
        (D.map (j,s) (k,t) (Fin.succ_le_succ_iff.mp q))).trans
        (congrArg (C.seq f) (D.mul _ _ _ _ _))
    · exact False.elim (Nat.not_succ_le_zero _ p)
    · exact False.elim (Nat.not_succ_le_zero _ p)
    · exact False.elim (Nat.not_succ_le_zero _ q)
    · rename_i i j k
      exact D.mul (i,r) (j,s) (k,t) (Fin.succ_le_succ_iff.mp p) (Fin.succ_le_succ_iff.mp q)

def attach (D : Gr C m n) (f : C.Hom a (D.obj (0,0))) : based C a m n :=
  ⟨cone D f,rfl⟩

theorem tail_attach (D : Gr C m n) (f : C.Hom a (D.obj (0,0))) :
    tail (attach D f) = D := rfl

theorem initial_attach (D : Gr C m n) (f : C.Hom a (D.obj (0,0))) :
    initial (attach D f) = f := by
  change C.seq f (D.map (0,0) (0,0) (Fin.zero_le _)) = f
  rw [D.unit,C.right]

private theorem compose {a₁ a₂ b₁ b₂ c₁ c₂ : C.Obj}
    (e : a₁ = a₂) (k : b₁ = b₂) (l : c₁ = c₂)
    {f : C.Hom a₁ b₁} {g : C.Hom b₁ c₁} {p : C.Hom a₂ b₂} {q : C.Hom b₂ c₂}
    (s : HEq f p) (t : HEq g q) : HEq (C.seq f g) (C.seq p q) := by
  cases e
  cases k
  cases l
  cases eq_of_heq s
  cases eq_of_heq t
  rfl

theorem leftMap (E : based C a m n) (r s : V n) :
    HEq (E.val.map (0,r) (0,s) (Fin.le_refl _)) (C.one a) :=
  Cat.Grid.compare_map E.property (0,r) (0,s) (Fin.le_refl _)

theorem fromLeft (E : based C a m n) (r s : V n) (j : V m) :
    HEq (E.val.map (0,r) (j.succ,s) (Fin.zero_le _))
      (C.seq (initial E) ((tail E).map (0,0) (j,s) (Fin.zero_le _))) := by
  have q : HEq (E.val.map (0,0) ((0 : V m).succ,0) (Fin.zero_le _)) (initial E) :=
    (cast_heq _ _).symm
  have p := compose (C := C) (left E r) (left E 0) rfl (leftMap E r 0) q
  rw [E.val.mul] at p
  have p := p.trans (heq_of_eq (C.left (initial E)))
  have k := compose (C := C) (left E r) rfl rfl p
    (HEq.rfl (a := E.val.map ((0 : V m).succ,0) (j.succ,s)
      (Fin.succ_le_succ_iff.mpr (Fin.zero_le _))))
  rw [E.val.mul] at k
  exact k

theorem attach_initial (E : based C a m n) : attach (tail E) (initial E) = E := by
  symm
  apply Subtype.ext
  apply Cat.Grid.ext
  · rintro ⟨i,r⟩
    change V (m+1) at i
    cases i using Fin.cases with
    | zero => exact left E r
    | succ i => rfl
  · rintro ⟨i,r⟩ ⟨j,s⟩ p
    change V (m+1) at i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact leftMap E r s
    · exact fromLeft E r s _
    · exact False.elim (Nat.not_succ_le_zero _ p)
    · rfl

def decompose (C : Cat.{u,v}) (a : C.Obj) (m n : Nat) :
    Iso (based C a m n) (Σ D : Gr C m n, C.Hom a (D.obj (0,0))) where
  toFun E := ⟨tail E,initial E⟩
  invFun z := attach z.1 z.2
  left := attach_initial
  right z := by
    rcases z with ⟨D,f⟩
    exact congrArg (Sigma.mk D) (initial_attach D f)

end RSTT.ClassifyingDiagram.Apex
