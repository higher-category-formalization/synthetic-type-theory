import FlatParameters.PropCommon

/-! Endpoint extension for a map. The witnesses over both endpoints
extend to a lift of the entire line. All these conditions concern
ordinary lines. Flat points enter in a later step. -/
namespace RSTT.FlatParameters.Detection
open TT LICS.Mode
variable {Γ : Env} {a b f g e h x u v z t : Expr} {i j : Nat}

abbrev I := Expr.basic .interval
abbrev lo := Expr.basic .lo
abbrev hi := Expr.basic .hi
def endAt (a f g t : Expr) := fiber a f (.two .app g t)
def powerFiber (a f g : Expr) := fiber a.power (powMap a f) g
def boundary (a f g : Expr) :=
  (endAt a f g lo).fn ((endAt a f g hi).fn (powerFiber a f g))
def full (a b f : Expr) := Expr.bind .pi b.power (boundary (a.wk 0) (f.wk 0) (.var 0))
def embedding (a b f : Expr) := Expr.bind .pi b
  (Test.prop (fiber (a.wk 0) (f.wk 0) (.var 0)))
def atLine (h g u v : Expr) := Expr.two .app (evaluate h g u) v

theorem sub_endAt (s : Sub) (a f g t : Expr) :
    sub s (endAt a f g t) = endAt (sub s a) (sub s f) (sub s g) (sub s t) := by
  simp only [endAt,sub_fiber,sub]

theorem sub_powerFiber (s : Sub) (a f g : Expr) :
    sub s (powerFiber a f g) = powerFiber (sub s a) (sub s f) (sub s g) := by
  simp only [powerFiber,sub_fiber,Expr.power,sub_fn,sub,sub_powMap]

theorem sub_boundary (s : Sub) (a f g : Expr) :
    sub s (boundary a f g) = boundary (sub s a) (sub s f) (sub s g) := by
  simp only [boundary,sub_endAt,sub_powerFiber,sub_fn,hi,lo,sub]

theorem sub_full (s : Sub) (a b f : Expr) :
    sub s (full a b f) = full (sub s a) (sub s b) (sub s f) := by
  simp only [full,sub,sub_boundary,Expr.power,sub_fn,sub_wk]; rfl

theorem sub_embedding (s : Sub) (a b f : Expr) :
    sub s (embedding a b f) = embedding (sub s a) (sub s b) (sub s f) := by
  simp only [embedding,sub,Test.sub_prop,sub_fiber,sub_wk]; rfl

theorem wk_endAt (a f g t : Expr) :
    (endAt a f g t).wk 0 = endAt (a.wk 0) (f.wk 0) (g.wk 0) (t.wk 0) := by
  simp only [wk_subst,sub_endAt]

theorem wk_powerFiber (a f g : Expr) :
    (powerFiber a f g).wk 0 = powerFiber (a.wk 0) (f.wk 0) (g.wk 0) := by
  simp only [wk_subst,sub_powerFiber]

theorem wkFull (hh : Judges Γ h (full a b f)) (w : Expr) :
    Judges (Γ.bind w) (h.wk 0) (full (a.wk 0) (b.wk 0) (f.wk 0)) := by
  have k := hh.wk w
  simp only [wk_subst,sub_full] at k
  simp only [← wk_subst] at k
  exact k

theorem wkEmbedding (he : Judges Γ e (embedding a b f)) (w : Expr) :
    Judges (Γ.bind w) (e.wk 0) (embedding (a.wk 0) (b.wk 0) (f.wk 0)) := by
  have k := he.wk w
  simp only [wk_subst,sub_embedding] at k
  simp only [← wk_subst] at k
  exact k

theorem run (hh : Judges Γ h (full a b f)) (hg : Judges Γ g b.power)
    (hu : Judges Γ u (endAt a f g lo)) (hv : Judges Γ v (endAt a f g hi)) :
    Judges Γ (atLine h g u v) (powerFiber a f g) := by
  have t := hh.app hg
  rw [← sub_replace,sub_boundary,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk] at t
  exact (t.applyFn hu).applyFn hv

theorem unique (he : Judges Γ e (embedding a b f)) (hx : Judges Γ x b) :
    Judges Γ (.two .app e x) (Test.prop (fiber a f x)) := by
  have t := he.app hx
  rw [← sub_replace,Test.sub_prop,sub_fiber,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk] at t
  exact t

section
variable (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j)) (hf : Judges Γ f (a.fn b))
include ha hb hf

theorem endTyped (hg : Judges Γ g b.power) (ht : Judges Γ t I) :
    Judges Γ (endAt a f g t) (.univ (max i j)) := fiberTyped ha hb hf (hg.applyFn ht)

theorem powerFiberTyped (hg : Judges Γ g b.power) :
    Judges Γ (powerFiber a f g) (.univ (max i j)) :=
  fiberTyped ha.power hb.power (powerAction ha hf) hg

theorem boundaryTyped (hg : Judges Γ g b.power) :
    Judges Γ (boundary a f g) (.univ (max i j)) := by
  have k := (endTyped ha hb hf hg (.basic .lo)).fn
    ((endTyped ha hb hf hg (.basic .hi)).fn (powerFiberTyped ha hb hf hg))
  simp only [Nat.max_self] at k
  exact k

theorem fullTyped : Judges Γ (full a b f) (.univ (max i j)) := by
  let w := b.power
  have z := Judges.here (Γ:=Γ) (a:=b.power)
  rw [wk_power] at z
  have k := Judges.pi hb.power (boundaryTyped (ha.wk w) (hb.wk w) (hf.wkFn w) z)
  rw [Nat.max_eq_right (Nat.le_max_right i j)] at k
  exact k

theorem embeddingTyped : Judges Γ (embedding a b f) (.univ (max i j)) := by
  have k := Judges.pi hb (Test.propTyped (fiberTyped (ha.wk b) (hb.wk b) (hf.wkFn b) .here))
  rw [Nat.max_eq_right (Nat.le_max_right i j)] at k
  exact k

end
end RSTT.FlatParameters.Detection
