import FlatParameters.ClippedMove

/-! Repacking both sums gives a path to the original point.
The cumulative-meet correction is then a retraction as a
whole simplex, including its proof coordinates. -/
namespace RSTT.FlatParameters.Probes.Clipped
open TT Probes.Descent Threshold Points Transpose
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

variable {Γ : Env} {u x y z : Expr} {n : Nat}


def insertTail (n : Nat) (u x : Expr) :=
  Expr.bind .lam (tailType n u x) (.pack (sectionType (n+1) (u.wk 0)) (x.wk 0) (.var 0))

theorem insertTyped (n : Nat) (hu : Judges Γ u eye) (hx : Judges Γ x eye) :
    Judges Γ (insertTail n u x) ((tailType n u x).fn (sectionType (n+1) u)) := by
  have ht : Judges Γ (tailType n u x) (.univ 0) :=
    .sigma (sectionTyped n hx) ((belowTyped hx hu).wk _)
  have v := Judges.here (Γ:=Γ) (a:=tailType n u x)
  rw [wk_subst,sub_tailType,← wk_subst,← wk_subst] at v
  unfold Expr.fn
  rw [wk_sectionType]
  refine .lam ht (.pack (sectionTyped (n+1) (hu.wk (tailType n u x))) (hx.wk _) ?_)
  change Judges _ _ (Expr.subst 0 (x.wk 0) (tailType n ((u.wk 0).wk 0) (.var 0)))
  rw [at_head]
  exact v

theorem insertBeta (n : Nat) (u x y : Expr) :
    Conv (.two .app (insertTail n u x) y) (.pack (sectionType (n+1) u) x y) := by
  apply Conv.trans .beta
  rw [← sub_replace,sub,sub_sectionType,sub_replace (u.wk 0),sub_replace (x.wk 0),
    Expr.sub_wk,Expr.sub_wk]
  exact .refl _

theorem repackBoth (hu : Judges Γ u eye) (hz : Judges Γ z (sectionType (n+1) u)) :
    ∃ s, Judges Γ s (.two .ident (tuple n u (.one .fst z) (next z) (.one .snd (.one .snd z))) z) := by
  have hx : Judges Γ (.one .fst z) eye := .fst hz
  have h : Judges Γ (.one .snd z)
      (Expr.subst 0 (.one .fst z) (tailType n (u.wk 0) (.var 0))) := .snd hz
  rw [at_head] at h
  have a := sectionTyped n hx
  have b := (belowTyped hx hu).wk (sectionType n (.one .fst z))
  have e := repackPathTyped a b h
  have w := (insertTyped n hu hx).ap (repackTyped (.sigma a b) h) h e
  have v := Judges.here (Γ:=Γ) (a:=eye)
  have d := Judges.sigma (sectionTyped n v) ((belowTyped v (hu.wk eye)).wk _)
  have h1 := tupleTyped hu hx (tailTyped hz) (boundTyped hz)
  have h2 := repackTyped (sectionTyped (n+1) hu) hz
  have t := w.conv (.ident (sectionTyped (n+1) hu) h1 h2) (.two (insertBeta ..) (insertBeta ..))
  exact ⟨_,(sectionTyped (n+1) hu).concat h1 h2 hz t (repackPathTyped (.basic .interval) d hz)⟩

theorem emptyPath (hz : Judges Γ z (sectionType 0 u)) :
    ∃ s, Judges Γ s (.two .ident (.one .refl (.basic .lo)) z) := by
  have h : Judges Γ z (.two .ident (.basic .lo) (.basic .lo)) := hz
  exact ⟨_,((((Judges.basic .intervalSet).app (.basic .lo)).app (.basic .lo)).app
    (.refl (.basic .lo))).app h⟩

theorem retractUnder (hu : Judges Γ u eye) (hz : Judges Γ z (sectionType n u)) :
    ∃ s, Judges Γ s (.two .ident (fill (entries n z) u) z) := by
  induction n generalizing u z with
  | zero =>
    simp only [entries,List.ofFn_zero]
    exact emptyPath hz
  | succ n ih =>
    have hx : Judges Γ (.one .fst z) eye := .fst hz
    have r := tailTyped hz
    have b := boundTyped hz
    have p := entriesPoint r
    obtain ⟨_,e⟩ := ih hx r
    have htail := fillTyped p hx
    have a := move p hu (minTyped hx hu) hx (boundedTyped hx hu) b b
    rw [entries,List.length_ofFn] at htail
    simp only [entries,List.length_ofFn] at a
    obtain ⟨_,ha⟩ := a
    obtain ⟨_,hb⟩ := tailPath hu hx htail r b e
    obtain ⟨_,hc⟩ := repackBoth hu hz
    have mid := tupleTyped hu hx htail b
    have last := tupleTyped hu hx r b
    have d := sectionTyped (n+1) hu
    have init := tupleTyped hu (minTyped hx hu) (fillTyped p (minTyped hx hu)) (boundedTyped hx hu)
    rw [entries,List.length_ofFn] at init
    have k := d.concat init mid hz ha (d.concat mid last hz hb hc)
    have v := fillTyped (entriesPoint hz) hu
    rw [entries,List.length_ofFn] at v
    change Judges Γ (fill (entries (n+1) z) u) (sectionType (n+1) u) at v
    rw [cons_entries] at v ⊢
    have f := onCons u (.one .fst z) (entries n (next z))
    simp only [entries,List.length_ofFn] at f
    simp only [entries,fill,List.length_cons,List.length_ofFn] at k v ⊢
    exact ⟨_,k.conv (.ident d v hz) (.two f.symm (.refl _))⟩

end RSTT.FlatParameters.Probes.Clipped
