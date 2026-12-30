import FlatParameters.Glue36Axis

/-! Use the flat second coordinate without assuming arbitrary interval points are endpoints. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

namespace A4
open RelativeGluing (Product Map mapping)
open TotalContraction (eachAt testAt pointwise)
variable {Γ : Env} {n : Nat} {x a b f l h e v : Expr}

theorem deriveCell (hn : n ≤ 1) (he : Judges Γ e (four 0))
    (hx : Judges Γ x (.univ n)) (ha : Judges Γ a ((Product x).fn (.univ 0)))
    (hb : Judges Γ b ((Product x).fn (.univ 0))) (hf : Judges Γ f (Map (Product x) a b))
    (hl : Judges Γ l (axis x a b f false)) (hh : Judges Γ h (axis x a b f true)) :
    ∃ t, Judges Γ t (cell x a b f) := by
  have k := ((preparedTyped Γ n hn).applyFn ((casesTyped Γ).applyFn he)).app hx
  rw [← sub_replace,sub_first] at k
  change Judges Γ _ (first x) at k
  have m := k.app ha
  rw [← sub_replace,sub_second,sub_replace,Expr.sub_wk] at m
  change Judges Γ _ (second x a) at m
  have j := m.app hb
  rw [← sub_replace,sub_third,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk] at j
  change Judges Γ _ (third x a b) at j
  have t := j.app hf
  rw [← sub_replace,sub_axes] at t
  simp only [sub_replace,Expr.sub_wk] at t
  exact ⟨_, (t.applyFn hl).applyFn hh⟩

theorem flatCell (hv : Judges Γ v (cell x a b f)) :
    ∃ t, Judges (Γ.snoc .flat (Product x)) t (testAt a b f) := by
  let Δ := Γ.snoc .flat (Product x)
  have z : Judges (Δ.lock .flat) (.var 0) ((Product x).wk 0) := .top (LICS.Mode.bottom _)
  have r : RenOK Γ Δ Nat.succ := RenOK.weak
  have u := hv.ren r
  have t : Judges Δ (rename Nat.succ v) (.bind .pi (rename Nat.succ (Product x))
      (rename (up Nat.succ) (cond (testAt a b f)))) := u
  rw [rename_succ,rename_succ] at t
  have k := t.app z.fromLock
  have c : replaceAt 0 (.var 0) ∘ up Nat.succ = Expr.var := by
    funext m; cases m <;> simp [Function.comp_apply, up, replaceAt]
  rw [← sub_replace,ren_sub,c,sub_id] at k
  have j := k.app (.introFlat z.snd)
  rw [← sub_replace,sub_fn,sub_replace,sub_replace,Expr.sub_wk] at j
  have y := z.snd.fromLock
  have l : Judges Δ (.one .introFlat (.one .snd (.var 0))) (flat I 0) := .introFlat z.snd
  have e := ((Judges.lam (Judges.flat (Judges.basic .interval)) (Judges.out .here)).app l)
  have p := (Judges.refl y).conv (.ident (.basic .interval) e y)
    (.two (.symm (.trans .beta .extract)) (.refl _))
  exact ⟨_,j.applyFn p⟩

theorem pointwiseOfEnds (hn : n ≤ 1) (he : Judges Γ e (four 0))
    (hx : Judges (Γ.lock .flat) x (.univ n))
    (ha : Judges (Γ.lock .flat) a ((Product x).fn (.univ 0)))
    (hb : Judges (Γ.lock .flat) b ((Product x).fn (.univ 0)))
    (hf : Judges (Γ.lock .flat) f (Map (Product x) a b))
    (hl : Judges Γ l (axis x a b f false)) (hh : Judges Γ h (axis x a b f true)) :
    ∃ t, Judges Γ t (pointwise (Product x) a b f) := by
  obtain ⟨_,k⟩ := deriveCell hn he hx.fromLock ha.fromLock hb.fromLock hf.fromLock hl hh
  obtain ⟨_,q⟩ := flatCell k
  exact ⟨_,FlatPi.lamTyped (Products.pairTyped hx (.basic .interval))
    (TotalContraction.testAtTyped ha hb hf) q⟩

end A4

end RSTT.FlatParameters.Derivation.Glue36
