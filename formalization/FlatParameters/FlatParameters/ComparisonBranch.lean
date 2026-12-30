import FlatParameters.ComparisonLocal

/-! Descent under two ordinary order assumptions in any context.
The split takes place in the proof of locality, never by choosing
an orientation as an ordinary term of a sum. -/
namespace RSTT.FlatParameters.Probes.Descent
open TT Derivation.GluingHorn Transpose LICS.Mode Threshold Points
set_option maxRecDepth 24000
set_option maxHeartbeats 3700000
variable {Γ Δ Θ : Env} {x y z : Expr} {r s : Ren}

def succeeds (Γ : Env) (z : Expr) := ∃ t, Judges Γ t (.two .app Unary.law z)
def combineAt (z x y : Expr) :=
  let w := Expr.two .app Unary.law z
  ((below x y).fn w).fn (((below y x).fn w).fn w)

theorem sub_combineAt (s : Sub) (z x y : Expr) :
    sub s (combineAt z x y) = combineAt (sub s z) (sub s x) (sub s y) := by
  simp only [combineAt,sub_fn,sub_below,sub]
  rfl

theorem combineAtTyped (hz : Judges Γ z Unary.base) (hx : Judges Γ x eye)
    (hy : Judges Γ y eye) : ∃ t, Judges Γ t (combineAt z x y) := by
  have w : Judges datum (.var 0) Unary.base := .here
  have a : Judges (datum.bind eye) (.var 0) eye := .here
  have b : Judges ((datum.bind eye).bind eye) (.var 0) eye := .here
  have h : ∃ t, Judges ((datum.bind eye).bind eye) t
      (combineAt (.var 2) (.var 1) (.var 0)) :=
    ⟨_, (((concreteTyped _).app ((w.wk eye).wk eye)).app (a.wk eye)).app b⟩
  have e : SubOK datum Γ (add none z) :=
    extend (a:=Unary.base) (μ:=plain) (start Γ) (by rw [constSub _ (Unary.baseTyped .empty)]; exact hz)
  obtain ⟨_,hk⟩ := h
  have k := hk.replace (extend (μ:=plain) (a:=eye) (extend (μ:=plain) (a:=eye) e hx) hy)
  rw [sub_combineAt] at k
  exact ⟨_, k⟩

theorem branch (hz : Judges Γ z Unary.base) (hx : Judges Γ x eye) (hy : Judges Γ y eye)
    (l : succeeds (Γ.bind (below x y)) (z.wk 0))
    (r : succeeds (Γ.bind (below y x)) (z.wk 0)) :
    succeeds Γ z := by
  obtain ⟨_,h⟩ := combineAtTyped hz hx hy
  obtain ⟨_,hl⟩ := l
  obtain ⟨_,hr⟩ := r
  exact ⟨_, (h.applyFn (.lam (belowTyped hx hy) hl)).applyFn (.lam (belowTyped hy hx) hr)⟩

theorem renBase (hz : Judges Γ z Unary.base) (e : RenOK Γ Δ r) :
    Judges Δ (rename r z) Unary.base := hz.ren e

theorem reflRen (Γ : Env) : RenOK Γ Γ id := by
  intro i a ρ h
  rw [rename_id]
  exact h

theorem compRen (e : RenOK Γ Δ r) (d : RenOK Δ Θ s) : RenOK Γ Θ (s ∘ r) := by
  intro i a ρ h
  have k := d (e h)
  rw [ren_ren] at k
  exact k

def Above (Γ : Env) (x y : Expr) := ∃ t, Judges Γ t (below y x)
def Chain (Γ : Env) (p : List Expr) := p.Pairwise (Above Γ)

theorem Above.ren (h : Above Γ x y) (e : RenOK Γ Δ r) : Above Δ (rename r x) (rename r y) := by
  obtain ⟨_,k⟩ := h
  exact ⟨_, k.ren e⟩

theorem Above.refl (hx : Judges Γ x eye) : Above Γ x x :=
  ⟨_,leSelf hx⟩

theorem Above.trans {u : Expr} (hx : Judges Γ x eye) (hy : Judges Γ y eye)
    (hu : Judges Γ u eye) (h : Above Γ x y) (k : Above Γ y u) : Above Γ x u := by
  obtain ⟨_,ht⟩ := transitivityTyped hu hy hx
  obtain ⟨_,hk⟩ := k
  obtain ⟨_,hh⟩ := h
  exact ⟨_, (ht.applyFn hk).applyFn hh⟩

theorem Above.fresh (Γ : Env) (x y : Expr) :
    Above (Γ.bind (below y x)) (rename Nat.succ x) (rename Nat.succ y) := by
  rw [rename_succ,rename_succ]
  exact ⟨_,Judges.here (a:=below y x)⟩

theorem pointRen {p : List Expr} (h : Point Γ p) (e : RenOK Γ Δ r) :
    Point Δ (p.map (rename r)) := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  exact (h _ hi).ren e

theorem pointPerm {p q : List Expr} (h : Point Γ p) (e : p.Perm q) : Point Γ q :=
  fun i hi => h i (e.mem_iff.mpr hi)

theorem chainRen {p : List Expr} (h : Chain Γ p) (e : RenOK Γ Δ r) :
    Chain Δ (p.map (rename r)) := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun h => Above.ren h e) h

end RSTT.FlatParameters.Probes.Descent
