import FlatParameters.CubePower

/-! Propositional fibers with chosen flat points make the map of
flat types invertible. The fiber comparison goes in the direction
from the flat fiber to the fiber of the flat map. -/
namespace RSTT.FlatParameters.Detection
open TT LICS.Mode
variable {Γ : Env} {a b f e p t x y z : Expr} {i j : Nat}

def contract (a x t : Expr) :=
  Expr.pack (contraction a) x (.bind .lam a (evaluate (t.wk 0) (x.wk 0) (.var 0)))

theorem contractTyped (ha : Judges Γ a (.univ i)) (hx : Judges Γ x a)
    (ht : Judges Γ t (Test.prop a)) :
    Judges Γ (contract a x t) (contraction a) := by
  refine Judges.pack (contractionTyped ha) hx ?_
  rw [Expr.subst,Expr.sub_wk]
  exact .lam ha (Test.applyProp (Test.wkProp ht a) (hx.wk a) .here)

def boxedEquiv (i j : Nat) (a b f y : Expr) :=
  Expr.pack (equivType (FlatFiber.left a f y) (FlatFiber.right a f y))
    (FlatFiber.forward a f y) (FlatFiber.comparison i j a b f y)

def atBox (i j : Nat) (a b f e p y : Expr) :=
  let k := max i j
  let d := FlatFiber.left a f y
  let r := FlatFiber.right a f y
  let q := Equiv.symm k k d r (boxedEquiv i j a b f y)
  let h := Test.flatProof (fiber a f y) (.two .app e y)
  let u := Expr.two .app (FlatFiber.forward a f y) (.one .introFlat (FlatPi.app p y))
  contract r u (Test.pull k k r q h)

def atFlat (i j : Nat) (a b f e p z : Expr) :=
  Expr.bind .letFlat z
    (atBox i j (a.wk 0) (b.wk 0) (f.wk 0) (e.wk 0) (p.wk 0) (.var 0))

def flatEquiv (i j : Nat) (a b f e p : Expr) :=
  Expr.bind .lam (.one .flat b)
    (atFlat i j (a.wk 0) (b.wk 0) (f.wk 0) (e.wk 0) (p.wk 0) (.var 0))

def flatTest (a b f : Expr) := invertible (.one .flat a) (.one .flat b) (.one .mapFlat f)
def flatBody (a f : Expr) :=
  contraction (fiber ((Expr.one .flat a).wk 0) ((Expr.one .mapFlat f).wk 0) (.var 0))

theorem branchBody (a f : Expr) :
    branch (flatBody a f) = contraction (FlatFiber.right (a.wk 0) (f.wk 0) (.var 0)) := by
  have v (w : Expr) : sub boxTop (w.wk 0) = w.wk 0 := branch_wk w
  simp only [branch, flatBody,sub_contraction,sub_fiber,v]; rfl

theorem instBody (a f z : Expr) :
    Expr.subst 0 z (flatBody a f) = contraction (fiber (.one .flat a) (.one .mapFlat f) z) := by
  rw [flatBody,← sub_replace,sub_contraction,sub_fiber,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk]
  rfl

theorem lockEmbedding (he : Judges (Γ.lock flat) e (embedding a b f))
    (w : Expr) (μ : Mode := plain) :
    Judges ((Γ.snoc μ w).lock flat) (e.wk 0) (embedding (a.wk 0) (b.wk 0) (f.wk 0)) := by
  rw [← wk_embedding]; exact he.wkLock w μ

theorem lockPoints (hp : Judges (Γ.lock flat) p (points a b f))
    (w : Expr) (μ : Mode := plain) :
    Judges ((Γ.snoc μ w).lock flat) (p.wk 0) (points (a.wk 0) (b.wk 0) (f.wk 0)) := by
  rw [← wk_points]; exact hp.wkLock w μ

section
variable (ha : Judges (Γ.lock flat) a (.univ i)) (hb : Judges (Γ.lock flat) b (.univ j))
    (hf : Judges (Γ.lock flat) f (a.fn b)) (he : Judges (Γ.lock flat) e (embedding a b f))
    (hp : Judges (Γ.lock flat) p (points a b f))
include ha hb hf

theorem flatTestTyped : Judges Γ (flatTest a b f) (.univ (max i j)) := by
  have k := invertibleTyped (.flat ha) (.flat hb) (.mapFlat hf)
  simp only [Nat.max_eq_right (Nat.le_max_right i j)] at k
  exact k

theorem boxedEquivTyped (hy : Judges (Γ.lock flat) y b) :
    Judges Γ (boxedEquiv i j a b f y)
      (equivType (FlatFiber.left a f y) (FlatFiber.right a f y)) :=
  packEquiv (FlatFiber.leftTyped ha hb hf hy) (FlatFiber.rightTyped ha hb hf hy)
    (FlatFiber.forwardTyped ha hb hf hy) (FlatFiber.comparisonTyped ha hb hf hy)

include he hp
theorem atBoxTyped (hy : Judges (Γ.lock flat) y b) :
    Judges Γ (atBox i j a b f e p y) (contraction (FlatFiber.right a f y)) := by
  have d := FlatFiber.leftTyped ha hb hf hy
  have r := FlatFiber.rightTyped ha hb hf hy
  have q := Equiv.symmTyped d r (boxedEquivTyped ha hb hf hy)
  have h := Test.flatProp (fiberTyped ha hb hf hy) (unique he hy)
  have u := (FlatFiber.forwardTyped ha hb hf hy).applyFn
    (.introFlat (pointAt ha.again hb.again hf.again hp hy.again))
  exact contractTyped r u (Test.pullTyped r d q h)

theorem atFlatTyped (hz : Judges Γ z (.one .flat b)) :
    Judges Γ (atFlat i j a b f e p z)
      (contraction (fiber (.one .flat a) (.one .mapFlat f) z)) := by
  let w := Expr.one .flat b
  have m : Judges (Γ.bind w) (flatBody a f) (.univ (max i j)) :=
    contractionTyped (fiberTyped ((Judges.flat ha).wk w) ((Judges.flat hb).wk w)
      ((Judges.mapFlat hf).wkFn w) .here)
  have k := atBoxTyped (ha.wkLock b flat) (hb.wkLock b flat) (hf.lockFn b flat)
    (lockEmbedding he b flat) (lockPoints hp b flat) (Judges.top (bottom _))
  rw [← branchBody] at k
  rw [← instBody]
  exact Judges.letFlat (LICS.Mode.refl plain) hb m k hz

theorem flatEquivTyped : Judges Γ (flatEquiv i j a b f e p) (flatTest a b f) := by
  let w := Expr.one .flat b
  exact .lam (.flat hb) (atFlatTyped (ha.wkLock w) (hb.wkLock w) (hf.lockFn w)
    (lockEmbedding he w) (lockPoints hp w) .here)

end
end RSTT.FlatParameters.Detection
