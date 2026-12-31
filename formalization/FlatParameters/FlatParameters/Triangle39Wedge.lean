import FlatParameters.Triangle39Edges
import FlatParameters.RelativeInterval
import FlatParameters.GluingEstimatesAt

/-! The shifted square has the same diagonal as the vertical line at t, and its right edge is the line at the upper endpoint. -/
namespace RSTT.FlatParameters.Derivation.Triangle39
open TT
open RelativeGluing (Product sub_Product productTyped)
open Triangle (I shape first second shapeTyped)
set_option maxRecDepth 32000
set_option maxHeartbeats 3400000
set_option pp.maxSteps 1500
variable {Γ : Env} {x u a b i j z t p : Expr}
def join (i j : Expr) := evaluate (.basic .join) i j
def straight (i : Expr) := Expr.bind .lam I (coordinates (i.wk 0) (.var 0))
def across (j : Expr) := Expr.bind .lam I (coordinates (.var 0) (j.wk 0))
def wedge (t : Expr) := Expr.bind .lam I (.bind .lam I
  (coordinates (join ((t.wk 0).wk 0) (.var 1)) (.var 0)))
theorem joinTyped (hi : Judges Γ i I) (hj : Judges Γ j I) : Judges Γ (join i j) I :=
  ((Judges.basic .join).applyFn hi).applyFn hj
theorem joinLo (ht : Judges Γ t I) : ∃ p, Judges Γ p (.two .ident (join t lo) t) :=
  ⟨_,(Judges.basic .interval).concat (joinTyped ht (.basic .lo))
    (joinTyped (.basic .lo) ht) ht (by
      have k := ((Judges.basic .joinComm).app ht).app (.basic .lo)
      change Judges Γ _ (.two .ident (join (Expr.subst 0 lo (t.wk 0)) lo) (join lo (Expr.subst 0 lo (t.wk 0)))) at k
      rw [Expr.sub_wk] at k
      exact k)
    ((Relative.Lattice.joinBTyped Γ).app ht)⟩
theorem joinHi (ht : Judges Γ t I) : ∃ p, Judges Γ p (.two .ident (join t hi) hi) :=
  ⟨_,(GluingHorn.cappedTyped Γ).app ht⟩

theorem sub_coordinates (s : Sub) (i j : Expr) :
    sub s (coordinates i j) = coordinates (sub s i) (sub s j) := by
  simp only [coordinates,evaluate,sub,constSub _ (joinPairTyped .empty)]
theorem sub_straight (s : Sub) (i : Expr) :
    sub s (straight i) = straight (sub s i) := by
  simp only [straight,sub,sub_coordinates,sub_wk]; rfl
theorem sub_wedge (s : Sub) (t : Expr) : sub s (wedge t) = wedge (sub s t) := by
  simp only [wedge,sub,sub_coordinates,join,evaluate,sub_wk]; rfl

theorem straightTyped (ht : Judges Γ t I) : Judges Γ (straight t) (I.fn shape) :=
  .lam (.basic .interval) (coordinatesTyped (ht.wk _) .here)
theorem acrossTyped (ht : Judges Γ t I) : Judges Γ (across t) (I.fn shape) :=
  .lam (.basic .interval) (coordinatesTyped .here (ht.wk _))
theorem wedgeTyped (ht : Judges Γ t I) : Judges Γ (wedge t) (I.fn (I.fn shape)) := by
  have e : Judges (Γ.bind I) (.var 0) I := .here
  exact .lam (.basic .interval) (.lam (.basic .interval)
    (coordinatesTyped (joinTyped ((ht.wk _).wk _) (e.wk _)) .here))

theorem straightBeta (t j : Expr) : Conv (.two .app (straight t) j) (coordinates t j) := by
  refine .trans .beta ?_
  rw [← sub_replace,sub_coordinates,sub_replace,Expr.sub_wk]
  exact .refl _
theorem acrossBeta (t i : Expr) : Conv (.two .app (across t) i) (coordinates i t) := by
  refine .trans .beta ?_
  rw [← sub_replace,sub_coordinates,sub_replace (t.wk 0),Expr.sub_wk]
  exact .refl _
theorem wedgeFirst (t i : Expr) : Conv (.two .app (wedge t) i) (straight (join t i)) := by
  refine .trans .beta ?_
  change Conv (Expr.subst 0 i (straight (join (t.wk 0) (.var 0)))) _
  rw [← sub_replace,sub_straight,sub_replace]
  simp only [join,evaluate,Expr.subst,Expr.sub_wk]
  exact .refl _
theorem wedgeBeta (t j k : Expr) :
    Conv (evaluate (wedge t) j k) (coordinates (join t j) k) :=
  .trans (.two (wedgeFirst _ _) (.refl _)) (straightBeta _ _)

theorem firstBeta (i j : Expr) : Conv (first (coordinates i j)) (join i j) := by
  refine .trans (.one (.two (.two joinPairBeta (.refl _)) (.refl _))) ?_
  refine .trans (.one (.two .beta (.refl _))) (.trans (.one .beta) ?_)
  refine .trans .fst ?_
  change Conv (join (Expr.subst 0 j (i.wk 0)) j) _
  rw [Expr.sub_wk]; exact .refl _
theorem secondBeta (i j : Expr) : Conv (second (coordinates i j)) j :=
  .trans (.one (.one (.two (.two joinPairBeta (.refl _)) (.refl _))))
    (.trans (.one (.one (.two .beta (.refl _)))) (.trans (.one (.one .beta))
      (.trans (.one .snd) .fst)))

theorem verticalPoint (hi : Judges Γ i I) (hj : Judges Γ j I) :
    ∃ p, Judges Γ p (.two .ident (coordinates i j) (coordinates (join i j) j)) := by
  have k := coordinatesTyped hi hj
  exact ⟨_,(retractionAt k).conv (.ident (shapeTyped Γ) k
      (coordinatesTyped (joinTyped hi hj) hj))
    (.two (.refl _) (.two (.two (.refl _) (firstBeta _ _)) (secondBeta _ _)))⟩

theorem overDiagonal (ht : Judges Γ t I) :
    ∃ p, Judges Γ p (.two .ident (straight t)
      (.bind .lam I (evaluate ((wedge t).wk 0) (.var 0) (.var 0)))) := by
  have h : Judges (Γ.bind I) (.var 0) I := .here
  have d := (wedgeTyped ht).wkFn I
  have q : Judges Γ (.bind .lam I (evaluate ((wedge t).wk 0) (.var 0) (.var 0)))
      (I.fn shape) := .lam (.basic .interval) ((d.applyFn h).applyFn h)
  have f := (straightTyped ht).wkFn I
  have g := q.wkFn I
  obtain ⟨_,u⟩ := verticalPoint (ht.wk I) h
  have e := u.conv (.ident (shapeTyped _) (f.applyFn h) (g.applyFn h))
  refine ⟨_,Ext.bodyTyped (.basic .interval) (shapeTyped _) (straightTyped ht) q
    (.lam (.basic .interval) (e ?_))⟩
  refine .two ?_ ?_
  · rw [wk_subst (straight t),sub_straight,← wk_subst]
    exact (straightBeta _ _).symm
  · refine .symm (.trans .beta ?_)
    change Conv (Expr.subst 0 (.var 0) (evaluate (((wedge t).wk 0).wk 1) (.var 0) (.var 0))) _
    rw [Expr.wk_wk (wedge t) (Nat.le_refl 0)]
    simp only [evaluate,Expr.subst,Expr.sub_wk]
    rw [wk_subst (wedge t),sub_wedge,← wk_subst]
    exact wedgeBeta _ _ _

theorem overRight (ht : Judges Γ t I) :
    ∃ p, Judges Γ p (.two .ident (straight hi) (.two .app (wedge t) hi)) := by
  have h : Judges Γ hi I := .basic .hi
  obtain ⟨_,p⟩ := joinHi ht
  have v := (Judges.basic .interval).reverse (joinTyped ht h) h p
  have m := (joinPairTyped Γ).ap h (joinTyped ht h) v
  have w := (wedgeTyped ht).applyFn h
  have e := (Judges.basic .interval).fn (shapeTyped Γ)
  have y := (straightTyped h)
  have a := Judges.piEta ((joinPairTyped Γ).applyFn h)
  have b := Judges.piEta ((joinPairTyped Γ).applyFn (joinTyped ht h))
  have l := e.concat y ((joinPairTyped Γ).applyFn h)
    ((joinPairTyped Γ).applyFn (joinTyped ht h)) a m
  have k := e.reverse (straightTyped (joinTyped ht h))
    ((joinPairTyped Γ).applyFn (joinTyped ht h)) b
  exact ⟨_,e.concat y ((joinPairTyped Γ).applyFn (joinTyped ht h)) w l
    (k.conv (.ident e ((joinPairTyped Γ).applyFn (joinTyped ht h)) w)
      (.two (.refl _) (wedgeFirst _ _).symm))⟩

end RSTT.FlatParameters.Derivation.Triangle39
