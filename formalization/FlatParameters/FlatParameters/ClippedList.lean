import FlatParameters.Clipped

/-! The actual projections of a simplex form a descending chain.
The order proof at any distance uses the adjacent comparisons
carried by its nested sums. -/
namespace RSTT.FlatParameters.Probes.Clipped
open TT Probes.Descent Threshold Points Transpose
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

variable {Γ : Env} {u x y z : Expr} {n : Nat}


def entries (n : Nat) (z : Expr) := List.ofFn (fun i : Fin n => get i.val z)
def projections (n : Nat) (z : Expr) :=
  List.ofFn (fun i : Fin n => Expr.two .app (proj n i) z)

theorem cons_entries (n : Nat) (z : Expr) :
    entries (n+1) z = .one .fst z :: entries n (next z) := by
  rw [entries,List.ofFn_succ]
  rfl

theorem boundTyped (hz : Judges Γ z (sectionType (n+1) u)) :
    Judges Γ (.one .snd (.one .snd z)) (below (.one .fst z) u) := by
  have h : Judges Γ (.one .snd z)
      (Expr.subst 0 (.one .fst z) (tailType n (u.wk 0) (.var 0))) := .snd hz
  rw [at_head] at h
  have w := Judges.snd h
  rw [Expr.sub_wk] at w
  exact w

theorem entriesPoint (hz : Judges Γ z (sectionType n u)) :
    Point Γ (entries n z) := by
  intro i hi
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
  exact getTyped hz j.isLt

theorem entriesAbove (hu : Judges Γ u eye) (hz : Judges Γ z (sectionType n u)) :
    Chain Γ (u :: entries n z) := by
  induction n generalizing u z with
  | zero => simp [Chain,entries]
  | succ n ih =>
    have a : Judges Γ (.one .fst z) eye := .fst hz
    have b := tailTyped hz
    have d := ih a b
    have e : Above Γ u (.one .fst z) := ⟨_,boundTyped hz⟩
    rw [cons_entries]
    refine List.pairwise_cons.mpr ⟨?_,d⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | h
    · exact e
    · exact Above.trans hu a (entriesPoint b _ h) e ((List.pairwise_cons.mp d).1 t h)

theorem projectionsPoint (hz : Judges Γ z (shape n)) : Point Γ (projections n z) := by
  intro i hi
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
  exact (projTyped Γ n j).applyFn hz

theorem descending (hz : Judges Γ z (shape n)) : Chain Γ (projections n z) := by
  have h := (List.pairwise_cons.mp (entriesAbove (.basic .hi) hz)).2
  unfold entries at h
  unfold Chain projections
  simp only [List.pairwise_iff_getElem,List.length_ofFn,List.getElem_ofFn] at h ⊢
  intro i j hi hj hij
  obtain ⟨t,ht⟩ := h i j hi hj hij
  let a := projBeta n ⟨i,hi⟩ z
  let b := projBeta n ⟨j,hj⟩ z
  exact ⟨_,ht.conv (belowTyped ((projTyped Γ n ⟨j,hj⟩).applyFn hz)
    ((projTyped Γ n ⟨i,hi⟩).applyFn hz))
    (.two (.two (.two (.refl _) b.symm) a.symm) b.symm)⟩

end RSTT.FlatParameters.Probes.Clipped
