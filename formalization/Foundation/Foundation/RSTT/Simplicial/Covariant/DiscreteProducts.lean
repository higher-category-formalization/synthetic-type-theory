import Foundation.RSTT.Simplicial.Covariant.Discrete

/-! RS 7.2 by exchanging the start condition with each product. -/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A D E : Ty sig n m} {x y z f g h a b c d u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {p : Point sig (n+1)}
  {l : Nat} {Δ : Ctx sig n l} {σ : TSub sig n m l}
  {Y : Ty sig (n+1) m} {P : Ty sig n (m+1)} {s : Point sig n}

def localPiAt (h : IsType B (Γ.snoc A) P) (d : Witness B (Γ.snoc A) (isLocal P))
    (t : HasType B Γ f (.pi A P)) (ax : Witness B Γ (A.weakFunext (rays P f.expand))) :
    Contr B Γ (rays (.pi A P) f) := by
  let w := t.regular.ctx.wf
  have b := t.rebase (.enter w lo)
  rw [Judgment.ps, Ty.ps] at b
  let u : Exchange B Γ lo line A (P.ps .weaken) (f.ps .weaken) :=
    ⟨⟨.truth⟩, h.regular.ctx.openCtx.2, h.rebase (.enter w line), b⟩
  have r := ax.contractPi (localAt d t.expand)
  have e : f.expand.ps .weaken = (f.ps .weaken).expand := by
    simp only [Tm.expand, Tm.ps, Tm.mixed]
    rfl
  unfold rays liftAt at r
  rw [e] at r
  unfold rays liftAt
  rw [Ty.ps]
  exact (JudgmentalRetract.mk u.iso.forward u.iso.backward u.iso.left).contract r

def discretePi (h : IsType B (Γ.snoc A) P) (d : Witness B (Γ.snoc A) (isDiscrete P))
    (ax : WeakFunext B Γ) : Witness B Γ (isDiscrete (.pi A P)) := by
  let t := h.regular.ctx.openCtx.2
  let l := Derivation.piF t h
  let r := t.wk l
  let k := (TypedSubst.shift l.extend).lift r.extend (.tyRefl r)
  have u := (localOfDiscrete d).subst k
  rw [isLocal_sub] at u
  have b := l.newest
  rw [Ty.sub] at b
  exact discreteOfLocal (localPiAt (h.replace k) u b
    (ax.atFamily (.next .here) (constantLine b.expand).start.form)).lam

def localShapeAt (w : WFContext B Γ) (h : IsType (B.over K) (Γ.ps .weaken) Y)
    (d : Witness (B.over K) (Γ.ps .weaken) (isLocal Y)) (t : HasType B Γ f (.shapePi K Y))
    (ax : Relative.Funext B Γ (.empty I) K) : Contr B Γ (rays (.shapePi K Y) f) := by
  let u : ShapeExchange B Γ lo line K Y (f.ps .weaken) :=
    ⟨⟨.truth⟩, w, h, t.rebase (.enter w.wf lo)⟩
  have e : ShapeExchange.face Y lo line (f.ps .weaken) = rays Y f.openSection := by
    simp only [ShapeExchange.face, ShapeExchange.flip, Tm.openSection, Tm.ps, Tm.ps_comp,
      rays, liftAt]
    rfl
  let r := u.right.contract (ax.atFamily .here u.right) (by rw [e]; exact localAt d t.openSection)
  exact (JudgmentalRetract.mk u.iso.forward u.iso.backward u.iso.left).contract r

def aboveTrans {j : Nat} {Θ : Ctx sig n j} (r : Relative.Above Γ Δ)
    (t : Relative.Above Δ Θ) : Relative.Above Γ Θ :=
  match t with
  | .here => r
  | .next a => .next (aboveTrans r a)

def discreteShape (w : WFContext B Γ) (h : IsType (B.over K) (Γ.ps .weaken) Y)
    (d : Witness (B.over K) (Γ.ps .weaken) (isDiscrete Y))
    (ax : Relative.Funext B Γ (.empty I) K) :
    Witness B Γ (isDiscrete (.shapePi K Y)) := by
  let t : IsType B Γ (.shapePi K Y) := (emptyData w h).form
  let k := t.extend.rebase (.enter w.wf K)
  have r := (localOfDiscrete d).typed.weaken k
  rw [Judgment.sub, isLocal_sub] at r
  have b := t.newest
  change HasType _ _ _ ((Ty.shapePi K Y).sub TSub.shift) at b
  let a : Relative.Funext B (Γ.snoc (.shapePi K Y)) (.empty I) K :=
    ⟨fun i z => ax.atFamily (aboveTrans (.next .here) i) z⟩
  exact discreteOfLocal (localShapeAt t.extend (h.weaken k) r.witness b a).lam

end RSTT.Simplicial.Segal
