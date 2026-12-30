import FamilyTransfer.FinStar.Yoneda

/-! Transport on the four basic maps and its determination by Yoneda. -/
namespace RSTT.Simplicial.Transfer.FinStar
open NerveYoneda Family

/-- Transport the basepoint, then the first and second non-basepoints. -/
def table {n : Nat} (f : Based 2 n) : V n × V n × V n :=
  (move f 0, move f 1, move f 2)

theorem table_eq {n : Nat} (f : Based 2 n) :
    table f = (0, f.act 1, f.act 2) := by
  rw [table, move_eq, move_eq, move_eq, f.fixed]

theorem swap_table : table swap = (0, 2, 1) := table_eq _

theorem first_table : table rho₁ = (0, 1, 0) := table_eq _

theorem second_table : table rho₂ = (0, 0, 1) := table_eq _

theorem fold_table : table fold = (0, 1, 1) := table_eq _

theorem permutation (x : V 2) :
    move swap (move swap x) = x ∧
    move rho₁ (move swap x) = move rho₂ x ∧
    move rho₂ (move swap x) = move rho₁ x ∧
    move fold (move swap x) = move fold x := by
  rw [← move_seq, ← move_seq, ← move_seq, ← move_seq,
    swap_swap, swap_first, swap_second, swap_fold, move_id]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- No reverse map can reconstruct both non-basepoints from their fold. -/
theorem no_retraction : ¬ ∃ g : Based 1 2, ∀ x, move g (move fold x) = x := by
  rintro ⟨g,h⟩
  have e : move fold 1 = move fold 2 :=
    (move_eq _ _).trans (fold_merges.trans (move_eq _ _).symm)
  exact (by decide : (1 : V 2) ≠ 2) ((h 1).symm.trans ((congrArg (move g) e).trans (h 2)))

/-- There are precisely two natural endomorphisms of the underlying family. -/
def zeroMap : NatMap underlying underlying where
  app _ _ := (0 : V _)
  natural f _ := (unpack f).fixed

theorem two_endomorphisms (g : NatMap underlying underlying) :
    g = zeroMap ∨ g = NatMap.id underlying := by
  have determination (h : NatMap underlying underlying) (e : evaluate g = evaluate h) :
      g = h :=
    (extend_evaluate g).symm.trans
      ((congrArg (extend (F := underlying)) e).trans (extend_evaluate h))
  rcases (show ∀ x : V 1, x = 0 ∨ x = 1 by decide) (evaluate g) with h | h
  · exact .inl (determination zeroMap h)
  · exact .inr (determination _ h)

theorem distinct : zeroMap ≠ NatMap.id underlying :=
  fun h => (by decide : (0 : V 1) ≠ 1) (congrArg evaluate h)

end RSTT.Simplicial.Transfer.FinStar
