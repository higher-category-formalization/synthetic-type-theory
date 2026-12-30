import Foundation.RSTT.Segal

/-!
# Lifts with and without specified target (RS 8.1–8.4)

Y is the family already pulled back to the generic line. Its right
endpoint may be presented by a judgmentally equal type D. The left
datum is only required to type check on the initial vertex.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A D E : Ty sig n m} {x y z f g h a b c d u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {p : Point sig (n+1)}
  {l : Nat} {Δ : Ctx sig n l} {σ : TSub sig n m l}
  {Y : Ty sig (n+1) m} {P : Ty sig n (m+1)} {s : Point sig n}

def liftAt (Y : Ty sig (n+1) m) (u : Tm sig n m) : Ty sig n m :=
  .ext lo line Y (u.ps .weaken)

def overHom (Y : Ty sig (n+1) m) (u v : Tm sig n m) : Ty sig n m :=
  .ext boundary₁ line Y (ends (u.ps .weaken) (v.ps .weaken) (.var 0))

def toTarget (Y : Ty sig (n+1) m) (u : Tm sig n m) : Ty sig n (m+1) :=
  overHom (Y.sub TSub.shift) (u.sub TSub.shift) (.var 0)

def lifts (Y : Ty sig (n+1) m) (u : Tm sig n m) (D : Ty sig n m) : Ty sig n m :=
  .sigma D (toTarget Y u)

theorem liftAt_sub (Y : Ty sig (n+1) m) (u : Tm sig n m) (σ : TSub sig n m l) :
    (liftAt Y u).sub σ = liftAt (Y.sub (σ.ps .weaken)) (u.sub σ) := by
  simp only [liftAt, Ty.sub, Tm.mixed]

theorem overHom_sub (Y : Ty sig (n+1) m) (u v : Tm sig n m) (σ : TSub sig n m l) :
    (overHom Y u v).sub σ = overHom (Y.sub (σ.ps .weaken)) (u.sub σ) (v.sub σ) := by
  simp only [overHom, ends, Ty.sub, Tm.sub, Tm.mixed]

theorem toTarget_inst (Y : Ty sig (n+1) m) (u v : Tm sig n m) :
    (toTarget Y u).sub (TSub.one v) = overHom Y u v := by
  rw [toTarget, overHom_sub, Tm.drop_inst, TSub.ps_one, Ty.drop_inst]
  rfl

theorem toTarget_sub (Y : Ty sig (n+1) m) (u : Tm sig n m) (σ : TSub sig n m l) :
    (toTarget Y u).sub (TSub.lift σ) = toTarget (Y.sub (σ.ps .weaken)) (u.sub σ) := by
  rw [toTarget, overHom_sub, Tm.shift_sub, TSub.ps_lift, Ty.shift_sub]
  rfl

theorem lifts_sub (Y : Ty sig (n+1) m) (u : Tm sig n m) (D : Ty sig n m) (σ : TSub sig n m l) :
    (lifts Y u D).sub σ = lifts (Y.sub (σ.ps .weaken)) (u.sub σ) (D.sub σ) := by
  rw [lifts, Ty.sub, toTarget_sub]
  rfl

structure Along (B : Base (Language.mk theory decls) n) (Γ : Ctx sig n m)
    (Y : Ty sig (n+1) m) (u : Tm sig n m) (D : Ty sig n m) where
  start : ExtensionData B Γ lo line Y (u.ps .weaken)
  target : IsType B Γ D
  finish : TyEq (B.over hi) (Γ.ps .weaken) Y (D.ps .weaken)

namespace Along

def close (f : Tm sig n m) : Tm sig n m := .pair (.eval f one) (.extLam line f.openSection)
def forget (f : Tm sig n m) : Tm sig n m := .extLam line f.snd.openSection

theorem close_sub (f : Tm sig n m) (σ : TSub sig n m l) :
    (close f).sub σ = close (f.sub σ) := by simp only [close, Tm.sub, Tm.openSection_sub]

theorem forget_sub (f : Tm sig n m) (σ : TSub sig n m l) :
    (forget f).sub σ = forget (f.sub σ) := by simp only [forget, Tm.sub, Tm.openSection_sub]

variable (d : Along B Γ Y u D)
include d

def wk (w : IsType B Γ A) :
    Along B (Γ.snoc A) (Y.sub TSub.shift) (u.sub TSub.shift) (D.sub TSub.shift) := by
  let k := fun (J : Shape interval) => w.extend.rebase (.enter w.regular.ctx.wf J)
  refine ⟨⟨⟨.truth⟩, w.extend, d.start.family.weaken (k line), ?_⟩,
    d.target.wk w, by rw [Ty.mixed]; exact d.finish.weaken (k hi)⟩
  rw [Tm.mixed]
  exact d.start.boundary.weaken (k lo)

def last (b : HasType B Γ v D) : HasType (B.over hi) (Γ.ps .weaken) (v.ps .weaken) Y :=
  .conv (b.rebase (.enter d.start.ctx.wf hi)) (.tySym d.finish)

def overlap (b : HasType B Γ v D) :
    TmEq (B.over (lo.inter hi)) (Γ.ps .weaken) (u.ps .weaken) (v.ps .weaken) Y :=
  let w := d.start.ctx.wf
  let t := genericMember (B := B) w (lo.inter hi)
  let bot : Holds (B.over (lo.inter hi)) .bot :=
    ⟨t.context, distinct (.trans t.proof.left t.proof.right)⟩
  .trans (.abortEq bot (d.start.boundary.restrict w (.interLeft lo hi)))
    (.sym (.abortEq bot ((d.last b).restrict w (.interRight lo hi))))

def both (b : HasType B Γ v D) : ExtensionData B Γ boundary₁ line Y
    (ends (u.ps .weaken) (v.ps .weaken) (.var 0)) :=
  let w := d.start.ctx.wf
  ⟨⟨.truth⟩, d.start.ctx, d.start.family,
    .glue (genericMember w boundary₁) (d.start.family.restrict w ⟨.truth⟩)
      (overBranch boundary₁ w d.start.boundary) (overBranch boundary₁ w (d.last b))
      (overBranch boundary₁ w (d.overlap b))⟩

def firstEq (b : HasType B Γ v D) :
    TmEq (B.over lo) (Γ.ps .weaken) (ends (u.ps .weaken) (v.ps .weaken) (.var 0))
      (u.ps .weaken) Y :=
  let w := d.start.ctx.wf
  let p := genericMember (B := B) w lo
  .betaL p (includeMember (.unionLeft lo hi) (.var 0) p) d.start.boundary.regular.out
    (overBranch lo w d.start.boundary) (overBranch lo w (d.last b)) (overBranch lo w (d.overlap b))

def lastEq (b : HasType B Γ v D) :
    TmEq (B.over hi) (Γ.ps .weaken) (ends (u.ps .weaken) (v.ps .weaken) (.var 0))
      (v.ps .weaken) Y :=
  let w := d.start.ctx.wf
  let p := genericMember (B := B) w hi
  .betaR p (includeMember (.unionRight lo hi) (.var 0) p) (d.last b).regular.out
    (overBranch hi w d.start.boundary) (overBranch hi w (d.last b)) (overBranch hi w (d.overlap b))

def family : IsType B (Γ.snoc D) (toTarget Y u) :=
  ((d.wk d.target).both d.target.newest).form

def form : IsType B Γ (lifts Y u D) := .sigmaF d.target d.family

def atOne (a : HasType B Γ f (liftAt Y u)) : HasType B Γ (.eval f one) D := by
  let w := d.start.ctx.wf
  have eq := d.finish.atMember typedOne ⟨w, .refl typedOne⟩
  simp only [Judgment.ps, Ty.ps_comp, PSub.weaken_single, Ty.ps_id] at eq
  exact .conv (.evalAt a typedOne ⟨w, .truth⟩ eq.regular.out.1) eq

def endLine (a : HasType B Γ f (liftAt Y u)) :
    TmEq (B.over hi) (Γ.ps .weaken) f.openSection ((Tm.eval f one).ps .weaken) Y := by
  let w := d.start.ctx.wf
  let t := genericMember (B := B) w hi
  have k := a.rebase (.enter w hi)
  simp only [liftAt, Judgment.ps, Ty.ps] at k
  have e := k.evalPointEq (.var 0) typedOne ⟨t.context, .truth⟩ ⟨t.context, .truth⟩ t
  rw [Ty.point_reopen] at e
  exact e

def closedBoundary (a : HasType B Γ f (liftAt Y u)) :
    TmEq (B.over boundary₁) (Γ.ps .weaken) f.openSection
      (ends (u.ps .weaken) ((Tm.eval f one).ps .weaken) (.var 0)) Y :=
  let w := d.start.ctx.wf
  let b := d.atOne a
  .localEq (genericMember w boundary₁) (a.openSection.restrict w ⟨.truth⟩) (d.both b).boundary
    (overBranch boundary₁ w ((a.openBoundary w).trans (d.firstEq b).sym))
    (overBranch boundary₁ w ((d.endLine a).trans (d.lastEq b).sym))

def closeTyped (a : HasType B Γ f (liftAt Y u)) : HasType B Γ (close f) (lifts Y u D) :=
  let b := d.atOne a
  .pair d.target d.family b (by rw [toTarget_inst]; exact (d.both b).intro a.openSection (d.closedBoundary a))

omit d in
def field (a : HasType B Γ f (lifts Y u D)) : HasType B Γ f.snd (overHom Y u f.fst) := by
  have h := Derivation.snd a
  rw [toTarget_inst] at h
  exact h

def openStart (a : HasType B Γ f (lifts Y u D)) :
    TmEq (B.over lo) (Γ.ps .weaken) f.snd.openSection (u.ps .weaken) Y :=
  let w := d.start.ctx.wf
  (((field a).openBoundary w).restrict w (.unionLeft lo hi)).trans (d.firstEq (.fst a))

def forgetTyped (a : HasType B Γ f (lifts Y u D)) : HasType B Γ (forget f) (liftAt Y u) :=
  d.start.intro (field a).openSection (d.openStart a)

def forgetClose (a : HasType B Γ f (liftAt Y u)) :
    TmEq B Γ (forget (close f)) f (liftAt Y u) := by
  let b := d.atOne a
  have h := Derivation.sndBetaOf d.family b (b := .extLam line f.openSection)
    (by rw [toTarget_inst]; exact (d.both b).intro a.openSection (d.closedBoundary a))
  rw [toTarget_inst] at h
  let t := (d.both b).openIntro a.openSection (d.closedBoundary a)
  exact (d.start.congr (h.openEq.trans t) (d.openStart (d.closeTyped a))).trans (.sym (.extEta a))

def recover (a : HasType B Γ f (lifts Y u D)) : TmEq B Γ f.fst (.eval (forget f) one) D := by
  let w := d.start.ctx.wf
  let e := (((field a).openBoundary w).restrict w (.unionRight lo hi)).trans (d.lastEq (.fst a))
  let t := d.start.openIntro (field a).openSection (d.openStart a)
  have r := (Derivation.eqConv ((t.restrict w ⟨.truth⟩).trans e) d.finish).atMember
    typedOne ⟨w, .refl typedOne⟩
  simp only [Judgment.ps, Tm.openSection, Tm.ps, Ty.ps_comp, Tm.ps_comp,
    PSub.weaken_single, Ty.ps_id, Tm.ps_id] at r
  exact r.sym

def closeForget (a : HasType B Γ f (lifts Y u D)) :
    TmEq B Γ (close (forget f)) f (lifts Y u D) := by
  let w := d.start.ctx.wf
  let t := d.start.openIntro (field a).openSection (d.openStart a)
  have e := (Derivation.extEta (field a)).trans
    ((d.both (.fst a)).congr t.sym ((field a).openBoundary w))
  change TmEq _ _ _ _ (overHom Y u f.fst) at e
  rw [← toTarget_inst] at e
  exact .sym (.trans (.sigmaEta a) (d.family.pairCongr (d.recover a) e))

/-- RS 8.4. Both composites compute by judgmental equality. -/
def iso : JudgmentalIso B Γ (liftAt Y u) (lifts Y u D)
    (.lam (close (.var 0))) (.lam (forget (.var 0))) := by
  let L : IsType B Γ (liftAt Y u) := d.start.form
  let R := d.form
  have x := L.newest
  have y := R.newest
  rw [liftAt_sub] at x
  rw [lifts_sub] at y
  refine .ofBodies ?_ ?_ ?_ ?_
  · rw [lifts_sub]; exact (d.wk L).closeTyped x
  · rw [liftAt_sub]; exact (d.wk R).forgetTyped y
  · rw [forget_sub, liftAt_sub]; exact (d.wk L).forgetClose x
  · rw [close_sub, lifts_sub]; exact (d.wk R).closeForget y

def contract (a : Contr B Γ (liftAt Y u)) : Contr B Γ (lifts Y u D) :=
  d.iso.contractRight a

def contractStart (a : Contr B Γ (lifts Y u D)) : Contr B Γ (liftAt Y u) :=
  (JudgmentalRetract.mk d.iso.forward d.iso.backward d.iso.left).contract a

end Along
end RSTT.Simplicial.Segal
