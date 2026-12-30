import FlatParameters.CubeTests

/-! Convert a proposition-valued family and a witness at every flat
point into the corresponding data for the projection. -/
namespace RSTT.FlatParameters.Detection
open TT LICS.Mode
variable {Γ : Env} {b p c y u v t : Expr} {i j : Nat}

def insert (b p y : Expr) :=
  Expr.bind .lam (.two .app p y) (Display.embed (b.wk 0) (p.wk 0) (y.wk 0) (.var 0))

def across (i j : Nat) (b p c y u v : Expr) :=
  let w := Display.over b p y
  let x := Display.get j b p y u
  let z := Display.get j b p y v
  let r := Display.embed b p y x
  let s := Display.embed b p y z
  let k := Expr.two .ap (insert b p y) (evaluate (.two .app c y) x z)
  let l := reverse (max i j) w r u (Display.embedGet i j b p y u)
  concat (max i j) w u s v (concat (max i j) w u r s l k) (Display.embedGet i j b p y v)

def fiberProp (i j : Nat) (b p c y : Expr) :=
  let s := Display.over b p y
  Expr.bind .lam s (.bind .lam (s.wk 0)
    (across i j (shift2 b) (shift2 p) (shift2 c) (shift2 y) (.var 1) (.var 0)))

def projectionEmbedding (i j : Nat) (b p c : Expr) :=
  Expr.bind .lam b (fiberProp i j (b.wk 0) (p.wk 0) (c.wk 0) (.var 0))

def support (b p : Expr) := FlatPi.pi b (Display.eval p)
def projectionPoints (b p t : Expr) :=
  FlatPi.lam b (Display.embed (b.wk 0) (p.wk 0) (.var 0) (FlatPi.app (t.wk 0) (.var 0)))

theorem wk_support (b p : Expr) : (support b p).wk 0 = support (b.wk 0) (p.wk 0) := by
  rw [wk_subst (support _ _)]
  simp only [support,FlatPi.sub_pi,Display.eval,sub,sub_wk]
  simp only [← wk_subst]; rfl

theorem insertBeta (b p y u : Expr) :
    Conv (.two .app (insert b p y) u) (Display.embed b p y u) := by
  apply Conv.trans .beta
  rw [← sub_replace,Display.sub_embed]
  simp only [sub_replace,Expr.sub_wk]; exact .refl _

section
variable (hb : Judges Γ b (.univ i)) (hp : Judges Γ p (b.fn (.univ j)))
include hb hp

theorem insertTyped (hy : Judges Γ y b) :
    Judges Γ (insert b p y) ((Expr.two .app p y).fn (Display.over b p y)) := by
  let w := Expr.two .app p y
  rw [Expr.fn,Display.wk_over]
  exact .lam (hp.applyFn hy)
    (Display.embedTyped (hb.wk w) (hp.wkFn w) (hy.wk w) (Judges.here (a:=w)))

theorem acrossTyped (hc : Judges Γ c (Test.pointwise b p)) (hy : Judges Γ y b)
    (hu : Judges Γ u (Display.over b p y)) (hv : Judges Γ v (Display.over b p y)) :
    Judges Γ (across i j b p c y u v) (.two .ident u v) := by
  have w := Display.overTyped hb hp hy
  have x := Display.getTyped hb hp hy hu
  have z := Display.getTyped hb hp hy hv
  have r := Display.embedTyped hb hp hy x
  have s := Display.embedTyped hb hp hy z
  have k := (insertTyped hb hp hy).ap x z (Test.applyProp (Test.pointAt hc hy) x z)
  have h := k.conv (.ident w r s) (.two (insertBeta _ _ _ _) (insertBeta _ _ _ _))
  have l := w.reverse r hu (Display.embedGetTyped hb hp hy hu)
  exact w.concat hu s hv (w.concat hu r s l h) (Display.embedGetTyped hb hp hy hv)

theorem fiberPropTyped (hc : Judges Γ c (Test.pointwise b p)) (hy : Judges Γ y b) :
    Judges Γ (fiberProp i j b p c y) (Test.prop (Display.over b p y)) := by
  let s := Display.over b p y
  let z := s.wk 0
  have hs := Display.overTyped hb hp hy
  have u := (Judges.here (Γ:=Γ) (a:=Display.over b p y)).wk z
  have v : Judges ((Γ.bind s).bind z) (.var 0) (shift2 (Display.over b p y)) := .here
  simp only [shift2,Display.wk_over] at u v
  exact .lam hs (.lam (hs.wk s) (acrossTyped ((hb.wk s).wk z) ((hp.wkFn s).wkFn z)
    (Test.wkPointwise (Test.wkPointwise hc s) z) ((hy.wk s).wk z) u v))

theorem projectionEmbeddingTyped (hc : Judges Γ c (Test.pointwise b p)) :
    Judges Γ (projectionEmbedding i j b p c) (embedding (Display.total b p) b (Display.fst b p)) := by
  rw [embedding,Display.wk_total,Display.wk_fst]
  exact .lam hb (fiberPropTyped (hb.wk b) (hp.wkFn b) (Test.wkPointwise hc b) .here)

end

section
variable (hb : Judges (Γ.lock flat) b (.univ i)) (hp : Judges (Γ.lock flat) p (b.fn (.univ j)))
include hp

theorem valueAtTop : Judges (Γ.snoc flat b) (Display.eval p) (.univ j) :=
  ((hp.lockFn b flat).applyFn (Judges.top (bottom _))).fromLock

theorem supportAt (ht : Judges Γ t (support b p)) (hy : Judges (Γ.lock flat) y b) :
    Judges Γ (FlatPi.app t y) (.two .app p y) := by
  have k := FlatPi.appTyped (valueAtTop hp) ht hy
  rw [Display.evalBeta] at k
  exact k

include hb
theorem supportTyped : Judges Γ (support b p) (.univ (max i j)) :=
  FlatPi.piTyped hb (valueAtTop hp)

theorem projectionPointsTyped (ht : Judges Γ t (support b p)) :
    Judges Γ (projectionPoints b p t) (points (Display.total b p) b (Display.fst b p)) := by
  have k := addFlat ht b
  rw [wk_support] at k
  have y : Judges ((Γ.snoc flat b).lock flat) (.var 0) (b.wk 0) := Judges.top (bottom _)
  refine FlatPi.lamTyped hb (fiberAtTop (Display.totalTyped hb hp) hb (Display.fstTyped hb hp)) ?_
  rw [Display.wk_total,Display.wk_fst]
  exact Display.embedTyped (hb.wkLock b flat).fromLock (hp.lockFn b flat).fromLock
    y.fromLock (supportAt (hp.lockFn b flat) k y)

end
end RSTT.FlatParameters.Detection
