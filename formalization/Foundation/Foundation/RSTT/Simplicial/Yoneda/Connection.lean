import Foundation.RSTT.Simplicial.Covariant.Naturality

/-!
# The connection Λf in the coslice (RS 3.5, 9.9)

The two comparisons in the guards are the only extra point data.
The connection is an ordinary term, so the calculus of points needs
no minimum operation. RS v5 p. 16 repeats the zero inputs for the
last two outer faces of Λf. We use the inputs one indicated by (3.4)
and prove all four faces and the diagonal from the stated formula.
-/
namespace RSTT.Simplicial.Segal.Connection

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A : Ty sig n m} {a x f : Tm sig n m} {s t : Point sig n}

def square (f : Tm sig n m) (t s : Point sig n) : Tm sig n m :=
  .glue (le t s) (le s t) (.eval f t) (.eval f s)

def row (f : Tm sig n m) (t : Point sig n) : Tm sig n m :=
  .extLam line (square (f.ps .weaken) (t.subst .weaken) (.var 0))

def lift (f : Tm sig n m) : Tm sig n m :=
  .extLam line (.pair f.openSection (row (f.ps .weaken) (.var 0)))

theorem lift_sub (f : Tm sig n m) (σ : TSub sig n m l) :
    (lift f).sub σ = lift (f.sub σ) := by
  simp only [lift, row, square, Tm.sub, Tm.openSection_sub, Tm.mixed]

theorem lift_ps (f : Tm sig n m) (ρ : PSub sig n l) :
    (lift f).ps ρ = lift (f.ps ρ) := by
  simp only [lift, row, square, Tm.ps, Tm.openSection, Tm.ps_comp, PSub.weaken_lift]
  rfl

variable (r : Edge B Γ A a x f)
include r

def pieces (ht : Typed B.cube t interval) (hs : Typed B.cube s interval) :
    Branches B Γ (le t s) (le s t) (.eval f t) (.eval f s) A := by
  let w := r.src.regular.ctx.wf
  let i := leForm ht hs
  let j := leForm hs ht
  refine ⟨⟨w, leTotal ht hs⟩, r.src.regular.out, (r.add i).eval ht, (r.add j).eval hs, ?_⟩
  let p : Holds (B.add (.conj (le t s) (le s t))) (.conj (le t s) (le s t)) :=
    bySlot (w.cons (.conj i j)) .here
  exact (r.add (.conj i j)).compare ht hs ⟨p.context, leAntisymm p.proof.left p.proof.right⟩

def diagonal (ht : Typed B.cube t interval) :
    TmEq B Γ (square f t t) (.eval f t) A :=
  (pieces r ht ht).betaL ⟨r.src.regular.ctx.wf, leRefl ht⟩

def left (ht : Typed B.cube t interval) (hs : Typed B.cube s interval)
    (e : Holds B (.eq zero t)) : TmEq B Γ (square f t s) a A :=
  ((pieces r ht hs).betaL ⟨e.context, .relCongr (S := sig) () e.proof (.refl hs) (lower hs)⟩).trans
    (r.start ht ⟨e.context, e.proof.symm⟩)

def bottom (ht : Typed B.cube t interval) (hs : Typed B.cube s interval)
    (e : Holds B (.eq zero s)) : TmEq B Γ (square f t s) a A :=
  ((pieces r ht hs).betaR ⟨e.context, .relCongr (S := sig) () e.proof (.refl ht) (lower ht)⟩).trans
    (r.start hs ⟨e.context, e.proof.symm⟩)

def right (ht : Typed B.cube t interval) (hs : Typed B.cube s interval)
    (e : Holds B (.eq t one)) : TmEq B Γ (square f t s) (.eval f s) A :=
  (pieces r ht hs).betaR ⟨e.context, .relCongr (S := sig) () (.refl hs) e.proof.symm (upper hs)⟩

def top (ht : Typed B.cube t interval) (hs : Typed B.cube s interval)
    (e : Holds B (.eq s one)) : TmEq B Γ (square f t s) (.eval f t) A :=
  (pieces r ht hs).betaL ⟨e.context, .relCongr (S := sig) () (.refl ht) e.proof.symm (upper ht)⟩

def rowBoundary (ht : Typed B.cube t interval) :
    TmEq (B.over boundary₁) (Γ.ps .weaken)
      (square (f.ps .weaken) (t.subst .weaken) (.var 0))
      (ends (a.ps .weaken) ((f.eval t).ps .weaken) (.var 0)) (A.ps .weaken) :=
  let w := r.src.regular.ctx.wf
  let u (K : Shape interval) := ht.subst (BaseMap.enter (B := B) w K).typed
  (endpoints r.src (r.eval ht)).unique
    (pieces (r.enter boundary₁) (u boundary₁) (.var 0)).paste
    (bottom (r.enter lo) (u lo) (.var 0) (genericMember w lo))
    (top (r.enter hi) (u hi) (.var 0) (genericMember w hi))

def rowEdge (ht : Typed B.cube t interval) :
    Edge B Γ A a (f.eval t) (row f t) :=
  let u := ht.subst (BaseMap.enter (B := B) r.src.regular.ctx.wf line).typed
  ⟨r.src, r.eval ht, (homData r.src (r.eval ht)).intro
    (pieces (r.enter line) u (.var 0)).paste (rowBoundary r ht)⟩

def rowZero (ht : Typed B.cube t interval) (e : Holds B (.eq zero t)) :
    TmEq B Γ (row f t) (identity a) (hom A a (f.eval t)) :=
  let i := BaseMap.enter (B := B) e.context line
  (homData r.src (r.eval ht)).congr
    (left (r.enter line) (ht.subst i.typed) (.var 0) (i.holds e)) (rowBoundary r ht)

def rowOne (ht : Typed B.cube t interval) (e : Holds B (.eq t one)) :
    TmEq B Γ (row f t) f (hom A a (f.eval t)) :=
  let i := BaseMap.enter (B := B) e.context line
  let h := (homData r.src (r.eval ht)).congr
    (right (r.enter line) (ht.subst i.typed) (.var 0) (i.holds e)) (rowBoundary r ht)
  let q := (outForm r.src).fiberEq (r.finish ht e)
  h.trans (.eqConv (Derivation.extEta r.arrow).sym
    (.tySym (by rw [outgoing_inst, outgoing_inst] at q; exact q)))

omit r in
theorem outgoing_ps (A : Ty sig n m) (a : Tm sig n m) (ρ : PSub sig n l) :
    (outgoing A a).ps ρ = outgoing (A.ps ρ) (a.ps ρ) := by
  rw [outgoing, hom_ps, Ty.mixed, Tm.mixed]
  rfl

omit r in
theorem square_ps (f : Tm sig n m) (t s : Point sig n) (ρ : PSub sig n l) :
    (square f t s).ps ρ = square (f.ps ρ) (t.subst ρ) (s.subst ρ) := rfl

def rowBeta (ht : Typed B.cube t interval) (hs : Typed B.cube s interval) :
    TmEq B Γ ((row f t).eval s) (square f t s) A := by
  let i := BaseMap.enter (B := B) r.src.regular.ctx.wf line
  let d := homData r.src (r.eval ht)
  have h := Derivation.extBeta d.inclusion d.ctx d.family d.boundary
    (pieces (r.enter line) (ht.subst i.typed) (.var 0)).paste (rowBoundary r ht)
    hs ⟨d.ctx.wf,.truth⟩
  change TmEq _ _ _ ((square (f.ps .weaken) (t.subst .weaken) (.var 0)).ps (.single s))
    ((A.ps .weaken).ps (.single s)) at h
  rw [square_ps, Tm.ps_comp, Point.subst_comp, Ty.ps_comp, PSub.weaken_single,
    Tm.ps_id, Point.subst_id, Ty.ps_id] at h
  exact h

omit r in
theorem row_ps (f : Tm sig n m) (t : Point sig n) (ρ : PSub sig n l) :
    (row f t).ps ρ = row (f.ps ρ) (t.subst ρ) := by
  rw [row, Tm.ps, square_ps, Tm.ps_comp, Point.subst_comp, PSub.weaken_lift,
    row, Tm.ps_comp, Point.subst_comp]
  rfl

def src : HasType B Γ (.pair a (identity a)) (.sigma A (outgoing A a)) :=
  .pair r.src.regular.out (outForm r.src) r.src
    (by rw [outgoing_inst]; exact (idEdge r.src).arrow)

def tgt : HasType B Γ (.pair x f) (.sigma A (outgoing A a)) :=
  .pair r.src.regular.out (outForm r.src) r.tgt (by rw [outgoing_inst]; exact r.arrow)

def body : HasType (B.over line) (Γ.ps .weaken)
    (.pair f.openSection (row (f.ps .weaken) (.var 0))) ((Ty.sigma A (outgoing A a)).ps .weaken) := by
  let d := r.enter line
  rw [Ty.ps, outgoing_ps]
  exact .pair d.src.regular.out (outForm d.src) (d.eval (.var 0))
    (by rw [outgoing_inst]; exact (rowEdge d (.var 0)).arrow)

def low : TmEq (B.over lo) (Γ.ps .weaken)
    (.pair f.openSection (row (f.ps .weaken) (.var 0))) ((Tm.pair a (identity a)).ps .weaken)
    ((Ty.sigma A (outgoing A a)).ps .weaken) := by
  let d := r.enter lo
  rw [Ty.ps, outgoing_ps, Tm.ps, identity_ps]
  refine (outForm d.src).pairCongr (edgeLow r) ?_
  rw [outgoing_inst]
  exact rowZero d (.var 0) (genericMember r.src.regular.ctx.wf lo)

def high : TmEq (B.over hi) (Γ.ps .weaken)
    (.pair f.openSection (row (f.ps .weaken) (.var 0))) ((Tm.pair x f).ps .weaken)
    ((Ty.sigma A (outgoing A a)).ps .weaken) := by
  let d := r.enter hi
  rw [Ty.ps, outgoing_ps, Tm.ps]
  refine (outForm d.src).pairCongr (edgeHigh r) ?_
  rw [outgoing_inst]
  exact rowOne d (.var 0) (genericMember r.src.regular.ctx.wf hi)

/-- The specific arrow of RS (9.9), available for every type A. -/
def edge : Edge B Γ (.sigma A (outgoing A a)) (.pair a (identity a)) (.pair x f) (lift f) :=
  edgeIntro (src r) (tgt r) (body r) (low r) (high r)

def beta (ht : Typed B.cube t interval) :
    TmEq B Γ ((lift f).eval t) (.pair (f.eval t) (row f t)) (.sigma A (outgoing A a)) := by
  let d := homData (src r) (tgt r)
  let e := (endpoints (src r) (tgt r)).unique
    ((body r).restrict d.ctx.wf d.inclusion) (low r) (high r)
  have h := Derivation.extBeta d.inclusion d.ctx d.family d.boundary (body r) e ht ⟨d.ctx.wf,.truth⟩
  simp only [Tm.ps, Tm.openSection, row_ps, Tm.ps_comp, Ty.ps_comp, PSub.weaken_single,
    Ty.ps_id, Tm.ps_id] at h
  exact h

end RSTT.Simplicial.Segal.Connection
