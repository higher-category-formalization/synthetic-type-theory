import FlatParameters.VertexGap

/-! A finite family of insertion tests suffices for vertex
detection. The list length is an external natural number, as in
the cube comparison rules. -/
namespace RSTT.FlatParameters.Probes.Threshold
open TT Transpose LICS.Mode
set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

variable {Γ : Env} {x y u l c d t v r s : Expr} {n : Nat}

theorem sub_below (e : Sub) (x y : Expr) :
    sub e (below x y) = below (sub e x) (sub e y) := by
  simp only [below,evaluate,sub]

theorem sub_operationType (e : Sub) (x y u l c d : Expr) :
    sub e (operationType x y u l c d) =
      operationType (sub e x) (sub e y) (sub e u) (sub e l) (sub e c) (sub e d) := by
  simp only [operationType,before,beyond,cut,sub_fn,disjoin,sub_below,sub]

def none : Sub := fun _ => .univ 0
theorem start (Γ : Env) : SubOK (span 0) Γ none := by intro i a μ e; cases e.1
theorem extendAt {σ : Sub} (e : SubOK (span n) Γ σ) (hx : Judges Γ x eye) :
    SubOK (span (n+1)) Γ (add σ x) :=
  extend (μ:=plain) (a:=eye) e hx

def assign (x y u l c d : Expr) :=
  add (add (add (add (add (add none x) y) u) l) c) d

theorem step (hx : Judges Γ x eye) (hy : Judges Γ y eye)
    (hu : Judges Γ u eye) (hl : Judges Γ l eye)
    (hc : Judges Γ c eye) (hd : Judges Γ d eye)
    (ht : Judges Γ t (below c d))
    (hv : Judges Γ v (before x l c)) (hr : Judges Γ r (beyond d u y))
    (hs : Judges Γ s (cut x y l)) :
    ∃ z, Judges Γ z (cut x y u) := by
  have e : SubOK (span 6) Γ (assign x y u l c d) :=
    extendAt (extendAt (extendAt (extendAt (extendAt (extendAt (start Γ) hx) hy) hu) hl) hc) hd
  have k := openedTyped.replace e
  rw [sub_operationType] at k
  exact ⟨_, (((k.applyFn ht).applyFn hv).applyFn hr).applyFn hs⟩

def transit := evaluate (.two .app (trans 0) eye) (.basic .meet) (.basic .meetAssoc)
def transitivity (x y u : Expr) := (below x y).fn ((below y u).fn (below x u))

theorem transitivityTyped (hx : Judges Γ x eye) (hy : Judges Γ y eye)
    (hu : Judges Γ u eye) : ∃ f, Judges Γ f (transitivity x y u) := by
  have t : Judges (span 3) (trans 0) (transitive 0) := transChecked.closed 0 _
  have r := ((t.app (.basic .interval)).app (.basic .meet)).app (.basic .meetAssoc)
  have w : Judges (span 3) (.two .app (evaluate transit (.var 2) (.var 1)) (.var 0))
      (transitivity (.var 2) (.var 1) (.var 0)) :=
    ((r.app (coordinate (i:=2) (by decide))).app (coordinate (i:=1) (by decide))).app
      (coordinate (i:=0) (by decide))
  have z := w.replace (extendAt (extendAt (extendAt (start Γ) hx) hy) hu)
  simp only [transitivity,sub_fn,sub_below,sub] at z
  exact ⟨_, z⟩

def adjacent (P : Expr → Expr → Prop) : Expr → List Expr → Prop
| z, [] => P z (.basic .lo)
| z, y::ys => P z y ∧ adjacent P y ys

def gap (Γ : Env) (x y u l : Expr) :=
  ∃ c d t v r, Judges Γ c eye ∧ Judges Γ d eye ∧ Judges Γ t (below c d) ∧
    Judges Γ v (before x l c) ∧ Judges Γ r (beyond d u y)

theorem bottomCut (hx : Judges Γ x eye) (hy : Judges Γ y eye) :
    ∃ w, Judges Γ w (cut x y (.basic .lo)) := by
  obtain ⟨f,hf⟩ := transitivityTyped hx (.basic .lo) hy
  have ht : Judges Γ (below x (.basic .lo)) (.univ 0) :=
    .ident (.basic .interval) (((Judges.basic .meet).applyFn hx).applyFn (.basic .lo)) hx
  have q := hf.wkFn (below x (.basic .lo))
  rw [wk_fn] at q
  have h := q.applyFn .here
  have l : ∃ t, Judges Γ t (below (.basic .lo) y) := by
    have w : Judges (span 1) (.two .app (.basic .botLe) (.var 0)) (below (.basic .lo) (.var 0)) :=
      (Judges.basic .botLe).app (coordinate (by decide))
    have k := w.replace (extendAt (start Γ) hy)
    rw [sub_below] at k
    exact ⟨_, k⟩
  obtain ⟨_,hl⟩ := l
  exact ⟨_, .lam ht (h.applyFn (hl.wk _))⟩

theorem allCuts (hx : Judges Γ x eye) (hy : Judges Γ y eye)
    {p : List Expr} (hp : Points.Point Γ p)
    (hu : Judges Γ u eye) (h : adjacent (gap Γ x y) u p) :
    ∃ z, Judges Γ z (cut x y u) := by
  induction p generalizing u with
  | nil =>
    obtain ⟨c,d,t,v,r,hc,hd,ht,hv,hr⟩ := h
    obtain ⟨s,hs⟩ := bottomCut hx hy
    exact step hx hy hu (.basic .lo) hc hd ht hv hr hs
  | cons i p ih =>
    obtain ⟨c,d,t,v,r,hc,hd,ht,hv,hr⟩ := h.1
    obtain ⟨s,hs⟩ := ih hp.tail hp.head h.2
    exact step hx hy hu hp.head hc hd ht hv hr hs

theorem detect (hx : Judges Γ x eye) (hy : Judges Γ y eye)
    {p : List Expr} (hp : Points.Point Γ p)
    (h : adjacent (gap Γ x y) (.basic .hi) p) :
    ∃ u, Judges Γ u (below x y) := by
  obtain ⟨z,hz⟩ := allCuts hx hy hp (.basic .hi) h
  have w : Judges (span 1) (.two .app (.basic .leTop) (.var 0)) (below (.var 0) (.basic .hi)) :=
    (Judges.basic .leTop).app (coordinate (by decide))
  have k := w.replace (extendAt (start Γ) hx)
  rw [sub_below] at k
  exact ⟨_, hz.applyFn k⟩

end RSTT.FlatParameters.Probes.Threshold
