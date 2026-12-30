import Semantics.Fibers
import Foundation.RSTT.Simplicial.TriangleRetract

/-!
# Proposition 3.6 on open terms

First, check the semantic conclusions of the three original declarations
for an arbitrary supported input derivation, without expanding their
metatheoretic proof terms. Then build small supported certificates for
the same judgments with a generic diagram variable of ground codomain.
-/
namespace RSTT.Semantics.Relative.Triangle

open Ordinary Interpretation Simplicial Simplicial.TriangleRetract

universe u v
variable {n m : Nat} {B : Base theory n} {Γ : Ctx sig n m}
  {A : Ty sig n m} {f : Tm sig n m} {p : Point sig n}
  {M : Interpretation.{u} sig} {G : Ground.{v}} {ρ : M.Env n} {γ : Store M G m}

abbrev Validates {z : Judgment sig n m} (_ : Derivation B Γ z)
    (ρ : M.Env n) (γ : Store M G m) := Result ρ γ Γ z

variable (ok : M.Models theory)
  (d : HasType B Γ f (.diagram (simplex 2) A)) (hd : Supported d) (w : Valid B Γ ρ γ)

/-- The same two guards as in TriangleRetract.branches. -/
private theorem equality (ok : M.Models theory) (w : Valid B Γ ρ γ)
    (wf : WF B.cube B.faces) (hp : Typed B.cube p (power 2))
    (l : M.test ρ (le p.fst p.snd)) (r : M.test ρ (le p.snd p.fst)) :
    M.eval ρ (diag p) = M.eval ρ p := by
  let U := B.add (.conj (le p.fst p.snd) (le p.snd p.fst))
  let e : Holds U (.conj (le p.fst p.snd) (le p.snd p.fst)) :=
    bySlot (wf.cons (.conj (leForm hp.fst hp.snd) (leForm hp.snd hp.fst))) .here
  exact (w.add (p := .conj _ _) ⟨l, r⟩).holds ok (diagEq hp e)

private theorem atMember {I : Cube sig} {D : Shape I} {x : Val M.Carrier}
    (h : member ρ γ (.diagram D A) (term ρ γ f)) (hx : M.Contains D x) :
    member ρ γ A ((term ρ γ f).atPoint x) := by
  have a := h.2.1 _ hx
  rw [member_ps, pull_weaken] at a
  exact a

private theorem sectionMem {I : Cube sig} {D : Shape I} {b : Tm sig (n+1) m}
    (h : ∀ x, M.Contains D x → member ρ γ A (term (push ρ x) γ b)) :
    member ρ γ (.diagram D A) (term ρ γ (.extLam D b)) := by
  simp only [Ty.diagram, Ty.shapePi, member, term, member_ps, pull_weaken]
  refine ⟨?_, ?_, fun _ e => False.elim e.2⟩
  · congr 1
    funext x hx
    rw [section_beta hx]
  · intro x hx
    rw [section_beta hx]
    exact h x hx

section OpenTerms
include ok hd w

theorem branches_valid (hp : Typed B.cube p (power 2)) :
    Validates (branches d hp).paste ρ γ ∧
    (M.test ρ (le p.fst p.snd) → M.test ρ (le p.snd p.fst) →
      Validates (branches d hp).agree ρ γ) := by
  have t : member ρ γ (.diagram (simplex 2) A) (term ρ γ f) := sound ok d hd w
  have a := atMember t ((w.points.atPoint (.pair hp.fst hp.fst) (simplex 2)).mp
    (w.holds ok (diagMember d.regular.ctx.wf hp)))
  constructor
  · simp only [Validates, Result, term]
    split
    · exact a
    · have cover : _ ∨ _ := w.holds ok (branches d hp).cover
      exact atMember t ((w.points.atPoint hp (simplex 2)).mp (cover.resolve_left ‹_›))
  · intro l r
    exact ⟨congrArg (term ρ γ f).atPoint (equality ok w d.regular.ctx.wf hp l r), a⟩

theorem extend_valid : Validates (extendTyped d) ρ γ := by
  apply sectionMem
  intro x h
  have t : member ρ γ (.diagram (simplex 2) A) (term ρ γ f) := sound ok d hd w
  have a : member (push ρ x) γ (.diagram (simplex 2) (A.ps .weaken))
      (term (push ρ x) γ (f.ps .weaken)) := by
    have p : member (push ρ x) γ ((Ty.diagram (simplex 2) A).ps .weaken)
        (term (push ρ x) γ (f.ps .weaken)) := by
      rw [member_ps, term_ps, pull_weaken]
      exact t
    simp only [Ty.diagram, Ty.shapePi, Ty.ps, Tm.ps, Ty.ps_comp, PSub.weaken_lift] at p ⊢
    exact p
  let hp : Typed (B.over square).cube (.var 0) (power 2) := .var 0
  let u := w.over h
  have wf := (BaseMap.enter (B := B) d.regular.ctx.wf square).wf
  suffices member (push ρ x) γ (A.ps .weaken)
      (term (push ρ x) γ (paste (f.ps .weaken) (.var 0))) by
    rw [member_ps, pull_weaken] at this
    exact this
  simp only [paste, term]
  split
  · exact atMember a ((u.points.atPoint (.pair hp.fst hp.fst) (simplex 2)).mp
      (u.holds ok (diagMember wf hp)))
  · have cover : _ ∨ _ := u.holds ok (branches (Diagram.enter d square) hp).cover
    exact atMember a ((u.points.atPoint hp (simplex 2)).mp (cover.resolve_left ‹_›))

theorem restrictExtend_valid : Validates (restrictExtend d) ρ γ := by
  have t : member ρ γ (.diagram (simplex 2) A) (term ρ γ f) := sound ok d hd w
  suffices e : term ρ γ (restrict (extend f)) = term ρ γ f from ⟨e, e.symm ▸ t⟩
  apply Eq.trans _ t.1.symm
  simp only [restrict, Tm.openSection, term, term_ps, pull_weaken]
  congr 1
  funext x hx
  have b := ok.inclusion inclusion hx
  have e : M.eval (push ρ x) (.var 0) = x := rfl
  rw [extend, term, e]
  refine Eq.trans (section_beta b (fun y _ =>
    term (push ρ y) γ (paste (f.ps .weaken) (.var 0)))) ?_
  simp only [paste, term, term_ps, pull_weaken]
  split
  · let hp : Typed (B.over (simplex 2)).cube (.var 0) (power 2) := .var 0
    have r := (w.over hx).holds ok (genericMember (B := B) d.regular.ctx.wf (simplex 2))
    exact congrArg (term ρ γ f).atPoint (equality ok (w.over hx)
      (BaseMap.enter (B := B) d.regular.ctx.wf (simplex 2)).wf hp ‹_› r)
  · rfl

end OpenTerms

/-! ## Ordinary function spaces on these fibers -/

namespace Functions

noncomputable section

/- A supported typing of the newly bound diagram variable is sufficient.
This can be supplied directly, without a support theorem for weakening. -/
variable (u : HasType B (Γ.snoc (.diagram (simplex 2) A)) (.var 0)
    (.diagram (simplex 2) (A.sub TSub.shift))) (hu : Supported u)

private theorem atShift (x : Value M G) {I : Cube sig} {D : Shape I} :
    member ρ (push γ x) (.diagram D (A.sub TSub.shift)) = member ρ γ (.diagram D A) := by
  funext y
  rw [← Ty.diagram_sub, member_sub]
  rfl

def forward (x : Fiber ρ γ (.diagram (simplex 2) A)) : Fiber ρ γ (.diagram square A) := by
  have v : Valid B (Γ.snoc (.diagram (simplex 2) A)) ρ (push γ x.val) :=
    ⟨w.points, w.faces, w.ctx, x.property⟩
  have t := extend_valid ok u hu v
  simp only [Validates, Result] at t
  rw [atShift] at t
  exact ⟨term ρ (push γ x.val) (extend (.var 0)), t⟩

def backward (ok : M.Models theory) (y : Fiber ρ γ (.diagram square A)) :
    Fiber ρ γ (.diagram (simplex 2) A) := by
  refine ⟨term ρ (push γ y.val) (restrict (.var 0)), ?_⟩
  rw [← atShift y.val]
  apply sectionMem
  intro x h
  rw [member_sub]
  have t := y.property.2.1 x (ok.inclusion inclusion h)
  rw [member_ps, pull_weaken] at t
  exact t

/-- The identity of maps in the external dependent-function model.
The maps evaluate exactly the two bodies used in the internal retract. -/
theorem equation :
    backward (A := A) (ρ := ρ) (γ := γ) ok ∘ forward ok w u hu = id := by
  funext x
  apply Subtype.ext
  have v : Valid B (Γ.snoc (.diagram (simplex 2) A)) ρ (push γ x.val) :=
    ⟨w.points, w.faces, w.ctx, x.property⟩
  have q := (restrictExtend_valid ok u hu v).1
  simp only [restrict, Tm.openSection, term, term_ps, pull_weaken] at q
  change term ρ (push γ (term ρ (push γ x.val) (extend (.var 0)))) (restrict (.var 0)) = x.val
  simp only [restrict, Tm.openSection, term, term_ps]
  exact q

end
end Functions

namespace Certificate
open Ordinary Interpretation Simplicial Simplicial.TriangleRetract

variable {n : Nat} {B : Base theory n} {p : Point sig n}

abbrev D (n m : Nat) (ψ : Shape (power 2)) : Ty sig n m := .diagram ψ .unit
abbrev ctx (n : Nat) : Ctx sig n 1 := .snoc .nil (D n 0 (simplex 2))

def context (w : WF B.cube B.faces) : WFContext B (ctx n) :=
  .snoc (.nil w) (.extF (.ofEmpty _) (.nil w)
    (.unitF (.nil (BaseMap.enter (B := B) w _).wf))
    (.abort (genericMember (B := B) w _) (.unitF (.nil (BaseMap.enter (B := B) w _).wf))))

def variableTerm (w : WF B.cube B.faces) : HasType B (ctx n) (.var 0) (D n 1 (simplex 2)) :=
  .var (context w) 0

def evalVar (hp : Typed B.cube p (power 2)) (h : Holds B ((simplex 2).atPoint p)) :
    HasType B (ctx n) (.eval (.var 0) p) .unit :=
  .evalAt (variableTerm h.context) hp h (.unitF (context h.context))

def two (w : WF B.cube B.faces) (hp : Typed B.cube p (power 2)) :
    Branches B (ctx n) (le p.fst p.snd) (le p.snd p.fst)
      (.eval (.var 0) (diag p)) (.eval (.var 0) p) .unit := by
  let l := leForm hp.fst hp.snd
  let r := leForm hp.snd hp.fst
  let U := B.add (.conj (le p.fst p.snd) (le p.snd p.fst))
  let e : Holds U (.conj (le p.fst p.snd) (le p.snd p.fst)) := bySlot (w.cons (.conj l r)) .here
  refine ⟨⟨w, leTotal hp.fst hp.snd⟩, .unitF (context w),
    evalVar (.pair hp.fst hp.fst) (diagMember (w.cons l) hp),
    evalVar hp (bySlot (w.cons r) .here), ?_⟩
  exact Derivation.pointOn (Γ := ctx (n+1)) (a := .eval (.var 0) (.var 0)) (A := .unit)
    (.pair hp.fst hp.fst) hp (diagMember (B := U) e.context hp) ⟨e.context, e.proof.right⟩
    (diagEq hp e) (evalVar (.var 0) (genericMember (B := U) e.context (simplex 2)))

def body (w : WF B.cube B.faces) (ψ : Shape (power 2)) :
    HasType (B.over ψ) (ctx (n+1)) (paste (.var 0) (.var 0)) .unit :=
  (two (BaseMap.enter (B := B) w ψ).wf (.var 0)).paste

def zeroFace (w : WF B.cube B.faces) :
    HasType (B.over (.empty (power 2))) (ctx (n+1)) .abort .unit :=
  .abort (genericMember (B := B) w _) (.unitF (context (BaseMap.enter (B := B) w _).wf))

def onEmpty (w : WF B.cube B.faces) :
    TmEq (B.over (.empty (power 2))) (ctx (n+1)) (paste (.var 0) (.var 0)) .abort .unit :=
  .abortEq (genericMember (B := B) w _) (body w _)

def extension (w : WF B.cube B.faces) :
    HasType B (ctx n) (extend (.var 0)) (D n 1 square) :=
  .extIntro (.ofEmpty _) (context w) (.unitF (context (BaseMap.enter (B := B) w _).wf))
    (zeroFace w) (body w _) (onEmpty w)

def compute (w : WF B.cube B.faces) :
    TmEq B (ctx n) (restrict (extend (.var 0))) (.var 0) (D n 1 (simplex 2)) := by
  let C := B.over (simplex 2)
  let h := genericMember (B := B) w (simplex 2)
  let e := Derivation.extBeta (.ofEmpty square) (context (B := C) h.context)
    (.unitF (context (BaseMap.enter (B := C) h.context square).wf)) (zeroFace h.context)
    (body h.context square) (onEmpty h.context) (.var 0) (includeMember inclusion (.var 0) h)
  let r := (two (B := C) h.context (.var 0)).betaR h
  let a := genericMember (B := B) w (.empty (power 2))
  let y := B.over (.empty (power 2))
  let b : HasType y (ctx (n+1)) (.eval (extend (.var 0)) (.var 0)) .unit :=
    .evalAt (extension a.context) (.var 0) (includeMember (.ofEmpty _) (.var 0) a)
      (.unitF (context a.context))
  refine .trans ?_ (.sym (.extEta (variableTerm w)))
  exact Derivation.extLamEq (.ofEmpty _) (context w) (.unitF (context h.context)) (zeroFace w)
    (.trans e r) (.abortEq a b)

theorem checked (w : WF B.cube B.faces) (hp : Typed B.cube p (power 2)) :
    Supported (two (B := B) w hp).paste ∧ Supported (extension (B := B) w) ∧
    Supported (compute (B := B) w) := by
  have c {k : Nat} {U : Base theory k} (v : WF U.cube U.faces) :
      Supported (context (B := U) v) := ⟨trivial, trivial, trivial, trivial⟩
  have ev {k : Nat} {U : Base theory k} {x : Point sig k} (t : Typed U.cube x (power 2))
      (q : Holds U ((simplex 2).atPoint x)) :
      Supported (evalVar t q) := ⟨c q.context, c q.context⟩
  have g {k : Nat} {U : Base theory k} {x : Point sig k} (v : WF U.cube U.faces)
      (t : Typed U.cube x (power 2)) : Supported (two (B := U) v t).paste := by
    let l := leForm t.fst t.snd
    let r := leForm t.snd t.fst
    let Z := U.add (.conj (le x.fst x.snd) (le x.snd x.fst))
    exact ⟨c (U := U) v, ev (U := U.add _) (.pair t.fst t.fst)
      (diagMember (B := U.add _) (v.cons l) t),
      ev t (U := U.add _) (bySlot (v.cons r) .here),
      ev (U := Z.over (simplex 2)) (.var 0) (genericMember (B := Z) (v.cons (.conj l r)) (simplex 2))⟩
  have b {k : Nat} {U : Base theory k} (v : WF U.cube U.faces) (ψ : Shape (power 2)) :
      Supported (body (B := U) v ψ) := g (BaseMap.enter (B := U) v ψ).wf (.var 0)
  have ex {k : Nat} {U : Base theory k} (v : WF U.cube U.faces) :
      Supported (extension (B := U) v) := by
    exact ⟨c (U := U) v, c (U := U.over square) (BaseMap.enter (B := U) v square).wf,
      c (U := U.over (.empty (power 2))) (BaseMap.enter (B := U) v _).wf,
      b (U := U) v square, b (U := U) v (.empty _)⟩
  refine ⟨g (U := B) w hp, ex (U := B) w, ?_⟩
  let C := B.over (simplex 2)
  let v := (BaseMap.enter (B := B) w (simplex 2)).wf
  let Y := B.over (.empty (power 2))
  let t := (BaseMap.enter (B := B) w (.empty (power 2))).wf
  exact ⟨⟨c (U := B) w, c (U := C) v, c (U := Y) t,
    ⟨ex (U := C) v, g (U := C) v (.var 0)⟩, ex (U := Y) t, c (U := Y) t⟩,
    c (U := B) w⟩

/-- The premise of Functions.equation has a direct certificate when
the variable has ground codomain. -/
theorem supportedVar (w : WF B.cube B.faces) :
    Supported (variableTerm (B := B) w) := ⟨trivial, trivial, trivial, trivial⟩

end Certificate

end RSTT.Semantics.Relative.Triangle
