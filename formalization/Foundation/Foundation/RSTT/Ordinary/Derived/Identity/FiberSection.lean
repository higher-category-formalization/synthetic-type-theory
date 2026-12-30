import Foundation.RSTT.Ordinary.Derived.Identity.Fibers

/-!
# Detecting equivalences from sections of the homotopy fibers

Suppose s(y) is a point of fib(f,y) and there is a path in the fiber
from s(f x) to (x,refl) for each x. Path induction on p : f x = y
then contracts every fiber. This argument does not require funext.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l : Nat}
  {B : Base T n} {Γ : Ctx S n m} {Θ : Ctx S n l}
  {A D E : Ty S n m} {P : Ty S n (m+1)} {C : Ty S n (m+2)}
  {a b c d p q f : Tm S n m}

variable {s : Tm S n (m+1)} {σ : TSub S n m l}

def Ty.fibers (A D : Ty S n m) (f : Tm S n m) : Ty S n (m+1) :=
  (A.sub TSub.shift).fiber (D.sub TSub.shift) (f.sub TSub.shift) (.var 0)

theorem Ty.fibers_inst (A D : Ty S n m) (f b : Tm S n m) :
    (A.fibers D f).sub (TSub.one b) = A.fiber D f b := by
  rw [fibers, fiber_sub, drop_inst, drop_inst, Tm.drop_inst]
  rfl

theorem Ty.fibers_sub (A D : Ty S n m) (f : Tm S n m) (σ : TSub S n m l) :
    (A.fibers D f).sub (TSub.lift σ) = (A.sub σ).fibers (D.sub σ) (f.sub σ) := by
  rw [fibers, fiber_sub, shift_sub, shift_sub, Tm.shift_sub]
  rfl

def Ty.fiberLine (A D : Ty S n m) (f : Tm S n m) (s : Tm S n (m+1)) (a b p : Tm S n m) :
    Ty S n m := .path (A.fiber D f b) (s.sub (TSub.one b)) (.pair a p)

theorem Ty.fiberLine_sub (A D : Ty S n m) (f : Tm S n m) (s : Tm S n (m+1))
    (a b p : Tm S n m) (σ : TSub S n m l) :
    (A.fiberLine D f s a b p).sub σ =
    (A.sub σ).fiberLine (D.sub σ) (f.sub σ) (s.sub (TSub.lift σ)) (a.sub σ) (b.sub σ) (p.sub σ) := by
  rw [fiberLine, sub, fiber_sub, Tm.inst_sub, Tm.sub]
  rfl

def Ty.atImage (A D : Ty S n m) (f : Tm S n m) (s : Tm S n (m+1)) : Ty S n (m+1) :=
  (A.sub TSub.shift).fiberLine (D.sub TSub.shift) (f.sub TSub.shift) (s.sub (TSub.lift TSub.shift))
    (.var 0) f.expand (.refl f.expand)

theorem Ty.atImage_sub (A D : Ty S n m) (f : Tm S n m) (s : Tm S n (m+1)) (σ : TSub S n m l) :
    (A.atImage D f s).sub (TSub.lift σ) =
    (A.sub σ).atImage (D.sub σ) (f.sub σ) (s.sub (TSub.lift σ)) := by
  simp only [atImage, fiberLine_sub, shift_sub, Tm.shift_sub, Tm.expand_sub, Tm.sub]
  rw [Tm.sub_comp s, TSub.lift_comp, TSub.shift_lift, Tm.sub_comp s, TSub.lift_comp]
  rfl

theorem Ty.atImage_inst (A D : Ty S n m) (f : Tm S n m) (s : Tm S n (m+1)) (a : Tm S n m) :
    (A.atImage D f s).sub (TSub.one a) = A.fiberLine D f s a (f.app a) (.refl (f.app a)) := by
  rw [atImage, fiberLine_sub, drop_inst, drop_inst, Tm.drop_inst, Tm.expand_inst,
    Tm.sub_comp _ (TSub.lift TSub.shift), TSub.lift_comp]
  have t : TSub.comp TSub.shift (TSub.one a) = Tm.var := rfl
  rw [t, TSub.lift_id, Tm.sub_id]
  simp only [Tm.sub, Tm.expand_inst]
  rfl

structure FiberSection (B : Base T n) (Γ : Ctx S n m) (A D : Ty S n m)
    (f : Tm S n m) (s : Tm S n (m+1)) where
  map : HasType B Γ f (A.arrow D)
  sectionTerm : HasType B (Γ.snoc D) s (A.fibers D f)

namespace FiberSection

def domain (u : FiberSection B Γ A D f s) : IsType B Γ A := u.map.regular.out.openPi.1
def target (u : FiberSection B Γ A D f s) : IsType B Γ D := u.sectionTerm.regular.ctx.openCtx.2

def subst (u : FiberSection B Γ A D f s) (h : TypedSubst B Γ Θ σ) :
    FiberSection B Θ (A.sub σ) (D.sub σ) (f.sub σ) (s.sub (TSub.lift σ)) := by
  let t := u.target.replace h
  constructor
  · rw [← Ty.arrow_sub]
    exact u.map.replace h
  · rw [← Ty.fibers_sub]
    exact u.sectionTerm.replace (h.lift t.extend (.tyRefl t))

def value (u : FiberSection B Γ A D f s) (y : HasType B Γ b D) :
    HasType B Γ (s.sub (TSub.one b)) (A.fiber D f b) := by
  rw [← Ty.fibers_inst]
  exact u.sectionTerm.replace (.one y.regular.ctx y)

def lineForm (u : FiberSection B Γ A D f s) (x : HasType B Γ a A)
    (q : HasType B Γ p (.path D (f.app a) b)) :
    IsType B Γ (A.fiberLine D f s a b p) :=
  let y := q.regular.out.openPath.2.2
  .pathF (u.map.fiber y) (u.value y) (u.map.fiberPair x q)

def atImage (u : FiberSection B Γ A D f s) : IsType B (Γ.snoc A) (A.atImage D f s) :=
  (u.subst (.shift u.domain.extend)).lineForm u.domain.newest (.introId u.map.expand)

def line (u : FiberSection B Γ A D f s) (x : HasType B Γ a A)
    (k : Witness B Γ (A.fiberLine D f s a (f.app a) (.refl (f.app a))))
    (q : HasType B Γ p (.path D (f.app a) b)) :
    Witness B Γ (A.fiberLine D f s a b p) := by
  let y := u.map.applyArrow x
  let z := y.genericPath
  let h := z.regular.ctx
  let r : TypedSubst B Γ _ TSub.dropTwo :=
    (TypedSubst.shift h.openCtx.1).comp (.shift h)
  have M := (u.subst r).lineForm (x.replace r) z
  have L := Witness.inductPath M (by
    rw [Ty.fiberLine_sub, Ty.drop_two, Ty.drop_two, Tm.drop_two, Tm.drop_two,
      Tm.sub_comp _ (TSub.lift TSub.dropTwo), TSub.lift_comp]
    have t : TSub.comp TSub.dropTwo (TSub.two (f.app a) (.refl (f.app a))) = Tm.var := rfl
    rw [t, TSub.lift_id, Tm.sub_id]
    exact k) q
  rw [Ty.fiberLine_sub, Ty.drop_two, Ty.drop_two, Tm.drop_two, Tm.drop_two,
    Tm.sub_comp _ (TSub.lift TSub.dropTwo), TSub.lift_comp] at L
  have t : TSub.comp TSub.dropTwo (TSub.two b p) = Tm.var := rfl
  rw [t, TSub.lift_id, Tm.sub_id] at L
  exact L

def contraction (u : FiberSection B Γ A D f s)
    (k : Witness B (Γ.snoc A) (A.atImage D f s)) (y : HasType B Γ b D) :
    Contr B Γ (A.fiber D f b) := by
  let H := u.map.fiber y
  let w := H.fieldsCtx
  let r : TypedSubst B Γ _ TSub.dropTwo := (TypedSubst.shift w.openCtx.1).comp (.shift w)
  have x : HasType B ((Γ.snoc A).snoc (D.fiberField f b)) (.var 1) (A.sub TSub.dropTwo) := by
    rw [TSub.dropTwo, ← Ty.sub_comp]
    exact .var w 1
  have q := H.openSigma.2.newest
  simp only [Ty.fiberField, Ty.sub, Tm.expand, Tm.sub, Ty.sub_comp, Tm.sub_comp] at q
  have i := k.subst (r.snoc x)
  rw [← TSub.lift_one_arg, ← Ty.sub_comp, Ty.atImage_sub, Ty.atImage_inst] at i
  have t := (u.subst r).line x i (b := b.sub TSub.dropTwo) q
  refine contractPair (u.value y) ?_
  change Path _ _ ((A.fiber D f b).sub TSub.dropTwo) _ _
  rw [Ty.fiber_sub, Tm.inst_sub]
  exact t

def equivalence (u : FiberSection B Γ A D f s)
    (k : Witness B (Γ.snoc A) (A.atImage D f s)) :
    Witness B Γ (A.isEquiv D f) := by
  let h := TypedSubst.shift u.target.extend
  have v := k.subst (h.lift (u.domain.wk u.target).extend (.tyRefl (u.domain.wk u.target)))
  rw [Ty.atImage_sub] at v
  exact ((u.subst h).contraction v u.target.newest).lam

end FiberSection

end RSTT.Ordinary
