import Foundation.RSTT.Simplicial.Covariant.DiscreteSegal

/-!
# Covariance as an internal type

Use one argument consisting of a line and a point above its start.
The open-section interface also accepts a line with fixed endpoints,
without a coercion between the two kinds of extension.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A D E : Ty sig n m} {x y z f g h a b c d u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {p : Point sig (n+1)}
  {l : Nat} {Δ : Ctx sig n l} {σ : TSub sig n m l}
  {Y : Ty sig (n+1) m} {P : Ty sig n (m+1)} {s : Point sig n}

variable {q : Tm sig (n+1) m}

abbrev fiberAt (P : Ty sig n (m+1)) (x : Tm sig n m) := P.sub (TSub.one x)

def through (P : Ty sig n (m+1)) (q : Tm sig (n+1) m) : Ty sig (n+1) m :=
  (P.ps .weaken).sub (TSub.one q)

theorem through_sub (P : Ty sig n (m+1)) (q : Tm sig (n+1) m) (σ : TSub sig n m l) :
    (through P q).sub (σ.ps .weaken) =
      through (P.sub (TSub.lift σ)) (q.sub (σ.ps .weaken)) := by
  rw [through, Ty.inst_sub, through, Ty.mixed, TSub.ps_lift]

theorem through_ps {j : Nat} (P : Ty sig n (m+1)) (q : Tm sig (n+1) m) (ρ : PSub sig n j) :
    (through P q).ps (PSub.lift ρ) = through (P.ps ρ) (q.ps (PSub.lift ρ)) := by
  simp only [through, Ty.mixed, TSub.ps_one, Ty.ps_comp, PSub.weaken_lift]

def alongEq (p : IsType B (Γ.snoc A) P)
    (e : TmEq (B.over K) (Γ.ps .weaken) q (x.ps .weaken) (A.ps .weaken)) :
    TyEq (B.over K) (Γ.ps .weaken) (through P q) ((fiberAt P x).ps .weaken) := by
  let w := p.regular.ctx.openCtx.1
  rw [fiberAt, Ty.mixed, TSub.ps_one]
  exact (p.rebase (.enter w.wf K)).fiberEq e

def edgeAlong (p : IsType B (Γ.snoc A) P) (r : Edge B Γ A x y f)
    (a : HasType B Γ u (fiberAt P x)) :
    Along B Γ (through P f.openSection) u (fiberAt P y) := by
  let w := a.regular.ctx
  let t := r.arrow.openBoundary w.wf
  let z := endpoints r.src r.tgt
  let l := (t.restrict w.wf (.unionLeft lo hi)).trans z.first
  let h := (t.restrict w.wf (.unionRight lo hi)).trans z.second
  exact ⟨⟨⟨.truth⟩, w, (p.rebase (.enter w.wf line)).instantiate
    r.arrow.openSection.regular.ctx r.arrow.openSection,
    .conv (a.rebase (.enter w.wf lo)) (.tySym (alongEq p l))⟩,
    p.instantiate w r.tgt, alongEq p h⟩

def lineStart (t : HasType B Γ f (.diagram line A)) : HasType B Γ (.eval f zero) A :=
  Diagram.eval t typedZero ⟨t.regular.ctx.wf, .truth⟩

def lineEnd (t : HasType B Γ f (.diagram line A)) : HasType B Γ (.eval f one) A :=
  Diagram.eval t typedOne ⟨t.regular.ctx.wf, .truth⟩

def lineLow (t : HasType B Γ f (.diagram line A)) :
    TmEq (B.over lo) (Γ.ps .weaken) f.openSection ((Tm.eval f zero).ps .weaken) (A.ps .weaken) :=
  let w := t.regular.ctx.wf
  let s := genericMember (B := B) w lo
  Diagram.evalEq (Diagram.enter t lo) (.var 0) typedZero ⟨s.context, .truth⟩ ⟨s.context, .truth⟩
    ⟨s.context, s.proof.symm⟩

def lineHigh (t : HasType B Γ f (.diagram line A)) :
    TmEq (B.over hi) (Γ.ps .weaken) f.openSection ((Tm.eval f one).ps .weaken) (A.ps .weaken) :=
  let w := t.regular.ctx.wf
  let s := genericMember (B := B) w hi
  Diagram.evalEq (Diagram.enter t hi) (.var 0) typedOne ⟨s.context, .truth⟩ ⟨s.context, .truth⟩ s

def lineAlong (p : IsType B (Γ.snoc A) P) (t : HasType B Γ f (.diagram line A))
    (a : HasType B Γ u (fiberAt P (.eval f zero))) :
    Along B Γ (through P f.openSection) u (fiberAt P (.eval f one)) :=
  let w := t.regular.ctx
  ⟨⟨⟨.truth⟩, w, (p.rebase (.enter w.wf line)).instantiate t.openSection.regular.ctx t.openSection,
    .conv (a.rebase (.enter w.wf lo)) (.tySym (alongEq p (lineLow t)))⟩,
    p.instantiate w (lineEnd t), alongEq p (lineHigh t)⟩

/-- Split presentation of the pullback along evaluation at zero. -/
def initialFiber (P : Ty sig n (m+1)) : Ty sig n (m+1) :=
  fiberAt (P.sub (TSub.lift TSub.shift)) (.eval (.var 0) zero)

def starts (A : Ty sig n m) (P : Ty sig n (m+1)) := Ty.sigma (.diagram line A) (initialFiber P)

def liftFamily (P : Ty sig n (m+1)) : Ty sig n (m+1) :=
  liftAt (through (P.sub (TSub.lift TSub.shift)) (Tm.var 0).fst.openSection) (.snd (.var 0))

def isCovariant (A : Ty sig n m) (P : Ty sig n (m+1)) : Ty sig n m :=
  .pi (starts A P) (liftFamily P).isContr

theorem genericFamily (P : Ty sig n (m+1)) (σ : TSub sig n m l) :
    (P.sub (TSub.lift TSub.shift)).sub (TSub.lift (TSub.lift σ)) =
      (P.sub (TSub.lift σ)).sub (TSub.lift TSub.shift) := by
  rw [Ty.sub_comp, Ty.sub_comp, TSub.lift_comp, TSub.shift_lift, TSub.lift_comp]

theorem genericInst (P : Ty sig n (m+1)) (x : Tm sig n m) :
    (P.sub (TSub.lift TSub.shift)).sub (TSub.lift (TSub.one x)) = P := by
  rw [Ty.sub_comp, TSub.lift_comp]
  change P.sub (TSub.lift Tm.var) = _
  rw [TSub.lift_id, Ty.sub_id]

theorem initialFiber_inst (P : Ty sig n (m+1)) (f : Tm sig n m) :
    (initialFiber P).sub (TSub.one f) = fiberAt P (.eval f zero) := by
  rw [initialFiber, fiberAt, Ty.inst_sub, genericInst]
  rfl

theorem starts_sub (A : Ty sig n m) (P : Ty sig n (m+1)) (σ : TSub sig n m l) :
    (starts A P).sub σ = starts (A.sub σ) (P.sub (TSub.lift σ)) := by
  rw [starts, Ty.sub, Ty.diagram_sub, initialFiber, fiberAt, Ty.inst_sub, genericFamily]
  rfl

theorem liftFamily_inst (P : Ty sig n (m+1)) (z : Tm sig n m) :
    (liftFamily P).sub (TSub.one z) = liftAt (through P z.fst.openSection) z.snd := by
  rw [liftFamily, liftAt_sub, through_sub, genericInst, Tm.openSection_sub]
  rfl

theorem liftFamily_sub (P : Ty sig n (m+1)) (σ : TSub sig n m l) :
    (liftFamily P).sub (TSub.lift σ) = liftFamily (P.sub (TSub.lift σ)) := by
  rw [liftFamily, liftAt_sub, through_sub, genericFamily, Tm.openSection_sub]
  rfl

theorem isCovariant_sub (A : Ty sig n m) (P : Ty sig n (m+1)) (σ : TSub sig n m l) :
    (isCovariant A P).sub σ = isCovariant (A.sub σ) (P.sub (TSub.lift σ)) := by
  rw [isCovariant, Ty.sub, Ty.isContr_sub, starts_sub, liftFamily_sub]
  rfl

theorem isCovariant_ps {j : Nat} (A : Ty sig n m) (P : Ty sig n (m+1)) (ρ : PSub sig n j) :
    (isCovariant A P).ps ρ = isCovariant (A.ps ρ) (P.ps ρ) := by
  simp only [isCovariant, starts, initialFiber, fiberAt, liftFamily, liftAt, through, Ty.diagram,
    Ty.shapePi, Ty.isContr, Ty.cone, Ty.fromPoint, Tm.openSection, Ty.ps, Tm.ps, Ty.mixed, Tm.mixed,
    TSub.ps_lift, TSub.ps_one, Ty.ps_comp, PSub.weaken_lift]
  rfl

def familyWk (p : IsType B (Γ.snoc A) P) (d : IsType B Γ D) :
    IsType B ((Γ.snoc D).snoc (A.sub TSub.shift)) (P.sub (TSub.lift TSub.shift)) :=
  let t := p.regular.ctx.openCtx.2.wk d
  p.replace ((TypedSubst.shift d.extend).lift t.extend (.tyRefl t))

def initialForm (p : IsType B (Γ.snoc A) P) : IsType B (Γ.snoc (.diagram line A)) (initialFiber P) := by
  let t := Diagram.form line p.regular.ctx.openCtx.2
  have g := t.newest
  rw [Ty.diagram_sub] at g
  exact (familyWk p t).instantiate t.extend (lineStart g)

def startsForm (p : IsType B (Γ.snoc A) P) : IsType B Γ (starts A P) :=
  .sigmaF (Diagram.form line p.regular.ctx.openCtx.2) (initialForm p)

def initial (r : HasType B Γ z (starts A P)) : HasType B Γ z.snd (fiberAt P (.eval z.fst zero)) := by
  have h := Derivation.snd r
  rw [initialFiber_inst] at h
  exact h

def liftForm (p : IsType B (Γ.snoc A) P) : IsType B (Γ.snoc (starts A P)) (liftFamily P) := by
  let t := startsForm p
  have r := t.newest
  rw [starts_sub] at r
  exact (lineAlong (familyWk p t) (.fst r) (initial r)).start.form

def covarianceForm (p : IsType B (Γ.snoc A) P) : IsType B Γ (isCovariant A P) :=
  .piF (startsForm p) (liftForm p).isContr

structure Covariant (B : Base (Language.mk theory decls) n) (Γ : Ctx sig n m) (A : Ty sig n m) (P : Ty sig n (m+1)) where
  family : IsType B (Γ.snoc A) P
  proof : Witness B Γ (isCovariant A P)

namespace Covariant
variable (c : Covariant B Γ A P)
include c

def sub (r : TypedSubst B Γ Δ σ) : Covariant B Δ (A.sub σ) (P.sub (TSub.lift σ)) :=
  let t := c.family.regular.ctx.openCtx.2.replace r
  ⟨c.family.replace (r.lift t.extend (.tyRefl t)), ⟨c.proof.term.sub σ, by
    rw [← isCovariant_sub]; exact c.proof.typed.replace r⟩⟩

def wk (h : IsType B Γ D) : Covariant B (Γ.snoc D) (A.sub TSub.shift) (P.sub (TSub.lift TSub.shift)) :=
  c.sub (.shift h.extend)

def enter (K : Shape I) : Covariant (B.over K) (Γ.ps .weaken) (A.ps .weaken) (P.ps .weaken) :=
  let j := BaseMap.enter (B := B) c.proof.typed.regular.ctx.wf K
  ⟨c.family.rebase j, ⟨c.proof.term.ps .weaken, by
    rw [← isCovariant_ps]; exact c.proof.typed.rebase j⟩⟩

def liftLine (t : HasType B Γ f (.diagram line A))
    (a : HasType B Γ u (fiberAt P (.eval f zero))) :
    Contr B Γ (liftAt (through P f.openSection) u) := by
  let k := initialForm c.family
  have b : HasType B Γ u ((initialFiber P).sub (TSub.one f)) := by rw [initialFiber_inst]; exact a
  let z := Derivation.pair t.regular.out k t b
  have r := Derivation.app c.proof.typed z
  rw [Ty.isContr_sub, liftFamily_inst] at r
  let w := t.regular.ctx
  let e := Derivation.fstBeta t.regular.out k t b
  have h := Derivation.sndBetaOf k t b
  rw [initialFiber_inst] at h
  let i := BaseMap.enter (B := B) w.wf lo
  have v := h.rebase i
  rw [Judgment.ps] at v
  let y := (c.family.rebase (.enter w.wf line)).fiberEq e.openEq
  refine r.witness.convertContr (.extEq ⟨.truth⟩ w y (.eqConv v ?_))
  exact .tySym (.tyTrans (y.restrict w.wf ⟨.truth⟩) (alongEq c.family (lineLow t)))

/-- Work with an open line and a *judgmental* identification at zero. -/
def liftBody (h : HasType (B.over line) (Γ.ps .weaken) q (A.ps .weaken))
    (e : TmEq (B.over lo) (Γ.ps .weaken) q (x.ps .weaken) (A.ps .weaken))
    (a : HasType B Γ u (fiberAt P x)) : Contr B Γ (liftAt (through P q) u) := by
  let w := a.regular.ctx
  let t := Derivation.shapeLam w h
  let b := Diagram.openBeta w h
  have l := ((b.restrict w.wf ⟨.truth⟩).trans e).atMember typedZero ⟨w.wf, .refl typedZero⟩
  simp only [Judgment.ps, Tm.openSection, Tm.ps, Ty.ps_comp, Tm.ps_comp, PSub.lift_comp,
    PSub.weaken_single, PSub.lift_id, Ty.ps_id, Tm.ps_id] at l
  let z := c.liftLine t (.conv a (.tySym (c.family.fiberEq l)))
  let r := (c.family.rebase (.enter w.wf line)).fiberEq b
  exact z.convertContr (.extEq ⟨.truth⟩ w r (.refl z.center.regular.out.openExt.boundary))

def liftEdge (r : Edge B Γ A x y f) (a : HasType B Γ u (fiberAt P x)) :
    Contr B Γ (liftAt (through P f.openSection) u) :=
  let t := r.arrow.openBoundary a.regular.ctx.wf
  c.liftBody r.arrow.openSection
    ((t.restrict a.regular.ctx.wf (.unionLeft lo hi)).trans (endpoints r.src r.tgt).first) a

/-- RS 8.2, with the target and the lift as separate fields. -/
def total (r : Edge B Γ A x y f) (a : HasType B Γ u (fiberAt P x)) :
    Contr B Γ (lifts (through P f.openSection) u (fiberAt P y)) :=
  (edgeAlong c.family r a).contract (c.liftEdge r a)

/-- RS 8.18 follows by taking a constant line, over any base. -/
def fiberDiscrete (a : HasType B Γ x A) : Witness B Γ (isDiscrete (fiberAt P x)) := by
  apply discreteFromRays (c.family.instantiate a.regular.ctx a)
  intro l Δ σ u r b
  simp only [Ty.inst_sub] at b ⊢
  let v := a.replace r
  let w := b.regular.ctx
  have z := (c.sub r).liftBody (v.rebase (.enter w.wf line))
    (.refl (v.rebase (.enter w.wf lo))) b
  rw [rays, Ty.mixed, TSub.ps_one]
  exact z

end Covariant

/-- Form the internal Π from covariance at the generic split start. -/
def covariantIntro (p : IsType B (Γ.snoc A) P)
    (h : ∀ {l} {Δ : Ctx sig n l} {σ : TSub sig n m l} {f u},
      TypedSubst B Γ Δ σ → HasType B Δ f (.diagram line (A.sub σ)) →
      HasType B Δ u (fiberAt (P.sub (TSub.lift σ)) (.eval f zero)) →
      Contr B Δ (liftAt (through (P.sub (TSub.lift σ)) f.openSection) u)) :
    Covariant B Γ A P := by
  let t := startsForm p
  have v := t.newest
  rw [starts_sub] at v
  exact ⟨p, (h (.shift t.extend) (.fst v) (initial v)).lam⟩

/-- Converse using precisely the endpoint presentation of 8.2. -/
def covariantOfTotal (p : IsType B (Γ.snoc A) P)
    (h : ∀ {l} {Δ : Ctx sig n l} {σ : TSub sig n m l} {x y f u},
      TypedSubst B Γ Δ σ → Edge B Δ (A.sub σ) x y f →
      HasType B Δ u (fiberAt (P.sub (TSub.lift σ)) x) →
      Contr B Δ (lifts (through (P.sub (TSub.lift σ)) f.openSection) u
        (fiberAt (P.sub (TSub.lift σ)) y))) :
    Covariant B Γ A P := by
  apply covariantIntro p
  intro l Δ σ f u r t a
  let k := edgeIntro (lineStart t) (lineEnd t) t.openSection (lineLow t) (lineHigh t)
  let w := t.regular.ctx
  let b := p.regular.ctx.openCtx.2.replace r
  let v := p.replace (r.lift b.extend (.tyRefl b))
  let z := (edgeAlong v k a).contractStart (h r k a)
  let y := (v.rebase (.enter w.wf line)).fiberEq (Diagram.openBeta w t.openSection)
  exact z.convertContr (.extEq ⟨.truth⟩ w y (.refl z.center.regular.out.openExt.boundary))

/-- Reindex along an ordinary map specified by its body. -/
def pullFamily (P : Ty sig n (m+1)) (d : Tm sig n (m+1)) :=
  fiberAt (P.sub (TSub.lift TSub.shift)) d

theorem pullFamily_sub (P : Ty sig n (m+1)) (d : Tm sig n (m+1)) (σ : TSub sig n m l) :
    (pullFamily P d).sub (TSub.lift σ) =
      pullFamily (P.sub (TSub.lift σ)) (d.sub (TSub.lift σ)) := by
  rw [pullFamily, fiberAt, Ty.inst_sub, genericFamily]
  rfl

theorem pullFamily_inst (P : Ty sig n (m+1)) (d : Tm sig n (m+1)) (x : Tm sig n m) :
    (pullFamily P d).sub (TSub.one x) = fiberAt P (d.sub (TSub.one x)) := by
  rw [pullFamily, fiberAt, Ty.inst_sub, genericInst]

theorem through_pull (P : Ty sig n (m+1)) (d : Tm sig n (m+1)) (q : Tm sig (n+1) m) :
    through (pullFamily P d) q = through P ((d.ps .weaken).sub (TSub.one q)) := by
  have a : (pullFamily P d).ps .weaken = pullFamily (P.ps .weaken) (d.ps .weaken) := by
    simp only [pullFamily, fiberAt, Ty.mixed, TSub.ps_one, TSub.ps_lift]
    rfl
  rw [through, a, pullFamily_inst]
  rfl

/-- RS 8.3. No assumption on the new base or on the map. -/
def Covariant.pull {d : Tm sig n (m+1)} (c : Covariant B Γ A P)
    (t : HasType B (Γ.snoc D) d (A.sub TSub.shift)) : Covariant B Γ D (pullFamily P d) := by
  let r := t.regular.ctx.openCtx.2
  apply covariantIntro (P := pullFamily P d) ((familyWk c.family r).instantiate r.extend t)
  intro l Δ σ f u v b a
  have h := r.replace v
  have s := t.replace (v.lift h.extend (.tyRefl h))
  rw [Judgment.sub, Ty.shift_sub] at s
  have k := s.rebase (.enter b.regular.ctx.wf line)
  rw [Judgment.ps, Ctx.ps, Ty.mixed _ TSub.shift] at k
  have j := s.rebase (.enter b.regular.ctx.wf lo)
  rw [Judgment.ps, Ctx.ps, Ty.mixed _ TSub.shift] at j
  have e := j.termCongr (.single (lineLow b).regular.ctx (lineLow b))
  have law : TSub.ps PSub.weaken (TSub.shift : TSub sig n l (l+1)) = TSub.shift := rfl
  rw [law, Ty.drop_inst, ← TSub.ps_one, ← Tm.mixed _ (TSub.one _)] at e
  have y := k.replace (TypedSubst.one b.openSection.regular.ctx b.openSection)
  rw [Judgment.sub, law, Ty.drop_inst] at y
  unfold fiberAt at a
  rw [pullFamily_sub, pullFamily_inst] at a
  rw [pullFamily_sub, through_pull]
  exact (c.sub v).liftBody y e a

end RSTT.Simplicial.Segal
