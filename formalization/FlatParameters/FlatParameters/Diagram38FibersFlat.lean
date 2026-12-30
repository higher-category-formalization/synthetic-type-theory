import FlatParameters.CubeFlat
import FlatParameters.Diagram38FibersOver

/-! Box a homotopy with the flat identity rule, then compare the two boxed fibers. -/
namespace RSTT.FlatParameters.Derivation.Diagram38.Fibers
open TT
open LICS.Mode
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

variable {Γ : Env} {a b c f g k t e y : Expr} {i j l : Nat}

def path (a f g k e : Expr) := FlatPi.lam a
  (inverseTerm (.two .flatId (twice (g.wk 0) (k.wk 0) (.var 0))
    (.two .app (f.wk 0) (.var 0))) (.one .introFlat (.two .app (e.wk 0) (.var 0))))

section
variable (ha : Judges (Γ.lock flat) a (.univ i)) (hb : Judges (Γ.lock flat) b (.univ j))
    (hc : Judges (Γ.lock flat) c (.univ l)) (hf : Judges (Γ.lock flat) f (a.fn c))
    (hg : Judges (Γ.lock flat) g (b.fn c)) (hk : Judges (Γ.lock flat) k (a.fn b))
    (he : Judges (Γ.lock flat) e (Specified.commutes a f g k))
include ha hc hf hg hk he

theorem triangle : Judges Γ (path a f g k e)
    (Specified.commutes (.one .flat a) (.one .mapFlat f) (.one .mapFlat g) (.one .mapFlat k)) := by
  apply Descent.onPoints (b:=Specified.triangle (f.wk 0) (g.wk 0) (k.wk 0) (.var 0)) (j:=l) ha
  · let w := Expr.one .flat a
    exact Judges.ident (.flat (hc.wkLock w))
      ((Judges.mapFlat (hg.lockFn w)).applyFn ((Judges.mapFlat (hk.lockFn w)).applyFn .here))
      ((Judges.mapFlat (hf.lockFn w)).applyFn .here)
  · have d (w : Expr) : sub boxTop (w.wk 0) = w.wk 0 := branch_wk w
    simp only [branch,Specified.triangle,twiceFlat,twice,sub,d]
    have z : Judges ((Γ.snoc flat a).lock flat) (.var 0) (a.wk 0) := .top (bottom _)
    have r := (hf.lockFn a flat).applyFn z
    have s := (hg.lockFn a flat).applyFn ((hk.lockFn a flat).applyFn z)
    have p := he.wkLock a flat
    rw [wk_subst (Specified.commutes _ _ _ _), Specified.sub_commutes, ← wk_subst, ← wk_subst,
      ← wk_subst, ← wk_subst] at p
    have h := p.app z
    simp only [Display.eval, twice, Expr.subst, Expr.sub_wk] at h
    have v := Judges.introFlat z
    have eq := Judges.ident (.flat (hc.wkLock a flat))
      ((Judges.mapFlat (hg.lockFn a flat)).applyFn ((Judges.mapFlat (hk.lockFn a flat)).applyFn v))
      ((Judges.mapFlat (hf.lockFn a flat)).applyFn v)
    exact (boxPath (hc.wkLock a flat) s r h).conv eq
      (.two (.symm (twiceFlatBeta _ _ _)) (.symm .mapFlat))

def comparison (i j l : Nat) (a b c f g k t e y : Expr) :=
  let p := FlatFiber.left a f y
  let q := FlatFiber.right a f y
  let r := FlatFiber.left b g y
  let s := FlatFiber.right b g y
  let h := over i j l (.one .flat a) (.one .flat b) (.one .flat c)
    (.one .mapFlat f) (.one .mapFlat g) (.one .mapFlat k) t (path a f g k e) (.one .introFlat y)
  let u := Detection.boxedEquiv i l a c f y
  let v := Equiv.symm (max j l) (max j l) r s (Detection.boxedEquiv j l b c g y)
  Equiv.compose (max i l) (max j l) p q r u (Equiv.compose (max i l) (max j l) q s r h v)

include hb in
theorem boxed (ht : Judges Γ t (invertible (.one .flat a) (.one .flat b) (.one .mapFlat k)))
    (hy : Judges (Γ.lock flat) y c) :
    Judges Γ (comparison i j l a b c f g k t e y)
      (equivType (.one .flat (fiber a f y)) (.one .flat (fiber b g y))) := by
  have p := FlatFiber.leftTyped ha hc hf hy
  have q := FlatFiber.rightTyped ha hc hf hy
  have r := FlatFiber.leftTyped hb hc hg hy
  have s := FlatFiber.rightTyped hb hc hg hy
  have u := Detection.boxedEquivTyped ha hc hf hy
  have v := Equiv.symmTyped r s (Detection.boxedEquivTyped hb hc hg hy)
  have h := ordinary (.flat ha) (.flat hb) (.flat hc) (.mapFlat hf) (.mapFlat hg) (.mapFlat hk)
    ht (triangle ha hc hf hg hk he) (.introFlat hy)
  exact Equiv.composeTyped p q r u (Equiv.composeTyped q s r h v)

end
end RSTT.FlatParameters.Derivation.Diagram38.Fibers
