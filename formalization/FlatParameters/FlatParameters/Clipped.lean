import FlatParameters.ClippedCube

/-! Every descending list is fixed coordinate by coordinate.
The untruncated paths compare the computed meets with the
original inputs, using the given order and ordinary congruence. -/
namespace RSTT.FlatParameters.Probes.Clipped
open TT Probes.Descent Threshold Points Transpose
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

variable {Γ : Env} {u x y z : Expr} {n : Nat}


theorem unchanged (hx : Judges Γ x eye) (hu : Judges Γ u eye) (hy : Judges Γ y eye)
    (h : Above Γ y x) (hz : Judges Γ z (.two .ident u y)) :
    ∃ t, Judges Γ t (.two .ident (minAt x u) x) := by
  obtain ⟨_,k⟩ := h
  have m : Judges Γ (.two .app (.basic .meet) x) (eye.fn eye) :=
    (Judges.basic .meet).applyFn hx
  exact ⟨_,(Judges.basic .interval).concat (minTyped hx hu) (minTyped hx hy) hx
    (m.ap hu hy hz) k⟩

theorem coordinateTyped {p : List Expr} (hp : Point Γ p) (hu : Judges Γ u eye)
    (i : Nat) (hi : i < p.length) :
    Judges Γ (get i (value p (clipUnder p.length u))) eye :=
  getTyped (valueTyped hp (clipUnderTyped p.length hu)) hi

theorem atList {p : List Expr} (hp : Point Γ p)
    (hu : Judges Γ u eye) (hy : Judges Γ y eye)
    (hz : Judges Γ z (.two .ident u y)) (hc : Chain Γ (y :: p))
    (i : Nat) (hi : i < p.length) :
    ∃ t, Judges Γ t (.two .ident (get i (value p (clipUnder p.length u))) p[i]) := by
  induction p generalizing i u y z with
  | nil => exact False.elim (Nat.not_lt_zero _ hi)
  | cons x xs ih =>
    have ht := coordinateTyped hp hu i hi
    obtain ⟨above,chain⟩ := List.pairwise_cons.mp hc
    obtain ⟨r,hr⟩ := unchanged hp.head hu hy (above x (List.mem_cons_self ..)) hz
    cases i with
    | zero =>
      exact ⟨_,hr.conv (.ident (.basic .interval) ht hp.head)
        (.two (readHead u x xs).symm (.refl _))⟩
    | succ i =>
      have w := Nat.lt_of_succ_lt_succ hi
      obtain ⟨_,k⟩ := ih hp.tail (minTyped hp.head hu) hp.head hr chain i w
      have a := hp.tail _ (List.getElem_mem (l:=xs) w)
      exact ⟨_,k.conv (.ident (.basic .interval) ht a)
        (.two (readTail u x xs i).symm (.refl _))⟩

theorem atChain (p : Fin n → Expr) (hp : Point Γ (List.ofFn p))
    (hc : Chain Γ (List.ofFn p)) (i : Fin n) :
    ∃ z, Judges Γ z (.two .ident (.two .app (proj n i) (value (List.ofFn p) (clip n))) (p i)) := by
  have top : Judges Γ (.basic .hi) eye := .basic .hi
  have k : Chain Γ (.basic .hi :: List.ofFn p) :=
    List.pairwise_cons.mpr ⟨fun x h => ⟨_,leTop (hp x h)⟩,hc⟩
  have h := atList hp top top (.refl top) k i.val (by simp)
  simp only [List.getElem_ofFn,List.length_ofFn,Fin.eta] at h
  obtain ⟨_,t⟩ := h
  have a := clipTyped Γ n
  have b : Judges Γ (value (List.ofFn p) (clip n)) (shape n) :=
    valueTyped hp (by rw [List.length_ofFn]; exact a)
  have q : Judges Γ (p i) eye := hp _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact ⟨_,t.conv (.ident (.basic .interval) ((projTyped Γ n i).applyFn b) q)
    (.two (projBeta n i _).symm (.refl _))⟩

end RSTT.FlatParameters.Probes.Clipped
