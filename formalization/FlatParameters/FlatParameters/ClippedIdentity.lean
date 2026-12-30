import FlatParameters.ClippedRetraction

/-! Applying the curried map to the actual projection terms
is homotopic to the identity on the raw simplex, in every dimension. -/
namespace RSTT.FlatParameters.Probes.Clipped
open TT Probes.Descent Threshold Points Transpose
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

variable {Γ : Env} {u x y z : Expr} {n : Nat}


theorem valueCongr (s t : Fin n → Expr) (h : ∀ i, Conv (s i) (t i))
    (l : List (Fin n)) (e : Conv x y) :
    Conv (value (l.map s) x) (value (l.map t) y) := by
  induction l generalizing x y with
  | nil => exact e
  | cons i is ih => exact ih (.two e (h i))

theorem projEntry (n : Nat) (z q : Expr) :
    Conv (value (projections n z) q) (value (entries n z) q) := by
  have h := valueCongr (fun i => Expr.two .app (proj n i) z)
    (fun i => get i.val z) (fun i => projBeta n i z) (List.ofFn id) (.refl q)
  rw [List.map_ofFn,List.map_ofFn] at h
  exact h

def round (n : Nat) (z : Expr) := value (projections n z) (clip n)

theorem roundTyped (hz : Judges Γ z (shape n)) : Judges Γ (round n z) (shape n) :=
  valueTyped (projectionsPoint hz) (by
    rw [projections,List.length_ofFn]
    exact clipTyped Γ n)

theorem roundTrip (hz : Judges Γ z (shape n)) :
    ∃ s, Judges Γ s (.two .ident (round n z) z) := by
  obtain ⟨_,h⟩ := retractUnder (.basic .hi) hz
  simp only [fill,entries,List.length_ofFn] at h
  exact ⟨_,h.conv (.ident (shapeTyped Γ n) (roundTyped hz) hz)
    (.two (projEntry n z (clip n)).symm (.refl _))⟩

theorem sub_round (s : Sub) (n : Nat) (z : Expr) :
    sub s (round n z) = round n (sub s z) := by
  unfold round projections
  rw [value_sub,List.map_ofFn,constSub _ (clipTyped .empty n)]
  have e : sub s ∘ (fun i : Fin n => Expr.two .app (proj n i) z) =
      (fun i : Fin n => Expr.two .app (proj n i) (sub s z)) := by
    funext i
    rw [Function.comp_apply,sub,constSub _ (projTyped .empty n i)]
  rw [e]

def action (n : Nat) := Expr.bind .lam (shape n) (round n (.var 0))

theorem newest (Γ : Env) (n : Nat) : Judges (Γ.bind (shape n)) (.var 0) (shape n) := by
  have h := Judges.here (Γ:=Γ) (a:=shape n)
  rw [wk_subst,constSub _ (shapeTyped .empty n)] at h
  exact h

theorem actionTyped (Γ : Env) (n : Nat) :
    Judges Γ (action n) ((shape n).fn (shape n)) := by
  unfold Expr.fn
  rw [wk_subst,constSub _ (shapeTyped .empty n)]
  exact .lam (shapeTyped Γ n) (roundTyped (newest Γ n))

theorem actionBeta (n : Nat) (z : Expr) :
    Conv (.two .app (action n) z) (round n z) := by
  apply Conv.trans .beta
  rw [← sub_replace,sub_round]
  exact .refl _

theorem retraction (Γ : Env) (n : Nat) :
    ∃ t, Judges Γ t (.bind .pi (shape n)
      (.two .ident (.two .app (action n) (.var 0)) (.var 0))) := by
  have v := newest Γ n
  obtain ⟨_,h⟩ := roundTrip v
  have e := h.conv (.ident (shapeTyped _ n) ((actionTyped _ n).applyFn v) v)
    (.two (actionBeta n _).symm (.refl _))
  exact ⟨_,.lam (shapeTyped Γ n) e⟩

end RSTT.FlatParameters.Probes.Clipped
