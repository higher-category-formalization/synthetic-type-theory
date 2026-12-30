import FlatParameters.DisplayPaths

/-! Sections and pointwise projection fibers, allowing different
universe levels at the term construction stage. -/
namespace RSTT.FlatParameters.Display
open TT
variable {Γ : Env} {a p x h t z u : Expr} {i j k : Nat}

def fiberBody (a p h : Expr) := over (a.wk 0) (p.wk 0) (eval h)
def sectionBody (p h : Expr) := Expr.two .app (p.wk 0) (eval h)
def lifts (x a p h : Expr) := Expr.bind .pi x (fiberBody a p h)
def sections (x p h : Expr) := Expr.bind .pi x (sectionBody p h)
def project (j : Nat) (x a p h z : Expr) :=
  Expr.bind .lam x (get j (a.wk 0) (p.wk 0) (eval h) (eval z))
def includeAt (x a p h u : Expr) :=
  Expr.bind .lam x (embed (a.wk 0) (p.wk 0) (eval h) (eval u))
def front (j : Nat) (x a p h : Expr) :=
  Expr.bind .lam (lifts x a p h) (project j (x.wk 0) (a.wk 0) (p.wk 0) (h.wk 0) (.var 0))
def rear (x a p h : Expr) :=
  Expr.bind .lam (sections x p h) (includeAt (x.wk 0) (a.wk 0) (p.wk 0) (h.wk 0) (.var 0))

theorem sub_lifts (s : Sub) (x a p h : Expr) :
    sub s (lifts x a p h) = lifts (sub s x) (sub s a) (sub s p) (sub s h) := by
  simp only [lifts, fiberBody, eval, sub, sub_over, sub_wk]; rfl

theorem sub_sections (s : Sub) (x p h : Expr) :
    sub s (sections x p h) = sections (sub s x) (sub s p) (sub s h) := by
  simp only [sections, sectionBody, eval, sub, sub_wk]; rfl

theorem sub_project (s : Sub) (j : Nat) (x a p h z : Expr) :
    sub s (project j x a p h z) =
      project j (sub s x) (sub s a) (sub s p) (sub s h) (sub s z) := by
  simp only [project, eval, sub, sub_get, sub_wk]; rfl

theorem sub_includeAt (s : Sub) (x a p h u : Expr) :
    sub s (includeAt x a p h u) =
      includeAt (sub s x) (sub s a) (sub s p) (sub s h) (sub s u) := by
  simp only [includeAt, eval, sub, sub_embed, sub_wk]; rfl

theorem sub_front (s : Sub) (j : Nat) (x a p h : Expr) :
    sub s (front j x a p h) = front j (sub s x) (sub s a) (sub s p) (sub s h) := by
  simp only [front, sub, sub_project, sub_lifts, sub_wk]; rfl

theorem sub_rear (s : Sub) (x a p h : Expr) :
    sub s (rear x a p h) = rear (sub s x) (sub s a) (sub s p) (sub s h) := by
  simp only [rear, sub, sub_includeAt, sub_sections, sub_wk]; rfl

theorem wk_lifts (x a p h : Expr) :
    (lifts x a p h).wk 0 = lifts (x.wk 0) (a.wk 0) (p.wk 0) (h.wk 0) := by
  simp only [wk_subst, sub_lifts]

theorem wk_sections (x p h : Expr) :
    (sections x p h).wk 0 = sections (x.wk 0) (p.wk 0) (h.wk 0) := by
  simp only [wk_subst, sub_sections]

theorem wk_front (j : Nat) (x a p h : Expr) :
    (front j x a p h).wk 0 = front j (x.wk 0) (a.wk 0) (p.wk 0) (h.wk 0) := by
  simp only [wk_subst, sub_front]

theorem wk_rear (x a p h : Expr) :
    (rear x a p h).wk 0 = rear (x.wk 0) (a.wk 0) (p.wk 0) (h.wk 0) := by
  simp only [wk_subst, sub_rear]

theorem frontAt (j : Nat) (x a p h z t : Expr) :
    Conv (evaluate (front j x a p h) z t) (get j a p (.two .app h t) (.two .app z t)) := by
  apply Conv.trans (.two .beta (.refl _))
  rw [← sub_replace, sub_project]
  simp only [sub_replace, Expr.sub_wk]
  apply Conv.trans .beta
  rw [← sub_replace, sub_get]
  simp only [sub_replace, evalBeta, Expr.sub_wk]; exact .refl _

theorem rearAt (x a p h u t : Expr) :
    Conv (evaluate (rear x a p h) u t) (embed a p (.two .app h t) (.two .app u t)) := by
  apply Conv.trans (.two .beta (.refl _))
  rw [← sub_replace, sub_includeAt]
  simp only [sub_replace, Expr.sub_wk]
  apply Conv.trans .beta
  rw [← sub_replace, sub_embed]
  simp only [sub_replace, evalBeta, Expr.sub_wk]; exact .refl _

theorem liftAt (hz : Judges Γ z (lifts x a p h)) (ht : Judges Γ t x) :
    Judges Γ (.two .app z t) (over a p (.two .app h t)) := by
  have w := hz.app ht
  rw [fiberBody, ← sub_replace, sub_over] at w
  simp only [sub_replace, evalBeta, Expr.sub_wk] at w
  exact w

theorem sectionAt (hu : Judges Γ u (sections x p h)) (ht : Judges Γ t x) :
    Judges Γ (.two .app u t) (.two .app p (.two .app h t)) := by
  have w := hu.app ht
  rw [sectionBody, Expr.subst, Expr.sub_wk, evalBeta] at w
  exact w

theorem liftWk (hz : Judges Γ z (lifts x a p h)) (w : Expr) :
    Judges (Γ.bind w) (z.wk 0) (lifts (x.wk 0) (a.wk 0) (p.wk 0) (h.wk 0)) := by
  rw [← wk_lifts]; exact hz.wk w

theorem sectionWk (hu : Judges Γ u (sections x p h)) (w : Expr) :
    Judges (Γ.bind w) (u.wk 0) (sections (x.wk 0) (p.wk 0) (h.wk 0)) := by
  rw [← wk_sections]; exact hu.wk w

section
variable (hx : Judges Γ x (.univ k)) (ha : Judges Γ a (.univ i))
    (hp : Judges Γ p (a.fn (.univ j))) (hh : Judges Γ h (x.fn a))
include hx ha hp hh

omit hx in
theorem fiberBodyTyped : Judges (Γ.bind x) (fiberBody a p h) (.univ (max i j)) :=
  overTyped (ha.wk x) (hp.wkFn x) ((hh.wkFn x).applyFn .here)

omit hx ha in
theorem sectionBodyTyped : Judges (Γ.bind x) (sectionBody p h) (.univ j) :=
  (hp.wkFn x).applyFn ((hh.wkFn x).applyFn .here)

theorem liftsTyped : Judges Γ (lifts x a p h) (.univ (max k (max i j))) :=
  .pi hx (fiberBodyTyped ha hp hh)

omit ha in
theorem sectionsTyped : Judges Γ (sections x p h) (.univ (max k j)) :=
  .pi hx (sectionBodyTyped hp hh)

theorem projectTyped (hz : Judges Γ z (lifts x a p h)) :
    Judges Γ (project j x a p h z) (sections x p h) :=
  .lam hx (getTyped (ha.wk x) (hp.wkFn x)
    ((hh.wkFn x).applyFn .here) (liftAt (liftWk hz x) .here))

theorem includeTyped (hu : Judges Γ u (sections x p h)) :
    Judges Γ (includeAt x a p h u) (lifts x a p h) :=
  .lam hx (embedTyped (ha.wk x) (hp.wkFn x)
    ((hh.wkFn x).applyFn .here) (sectionAt (sectionWk hu x) .here))

theorem frontTyped : Judges Γ (front j x a p h) ((lifts x a p h).fn (sections x p h)) := by
  let w := lifts x a p h
  have v := Judges.here (Γ:=Γ) (a:=lifts x a p h)
  rw [wk_lifts] at v
  rw [Expr.fn, wk_sections]
  exact .lam (liftsTyped hx ha hp hh)
    (projectTyped (hx.wk w) (ha.wk w) (hp.wkFn w) (hh.wkFn w) v)

theorem rearTyped : Judges Γ (rear x a p h) ((sections x p h).fn (lifts x a p h)) := by
  let w := sections x p h
  have v := Judges.here (Γ:=Γ) (a:=sections x p h)
  rw [wk_sections] at v
  rw [Expr.fn, wk_lifts]
  exact .lam (sectionsTyped hx hp hh)
    (includeTyped (hx.wk w) (ha.wk w) (hp.wkFn w) (hh.wkFn w) v)

end
end RSTT.FlatParameters.Display
