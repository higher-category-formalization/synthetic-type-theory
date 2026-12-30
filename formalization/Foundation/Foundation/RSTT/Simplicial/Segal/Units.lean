import Foundation.RSTT.Simplicial.Segal.Composition

/-!
# Identities and the two unit laws (RS 5.7–5.8)

The triangles compute on all three sides without a Segal hypothesis.
The two unit laws use the contraction of the type of composites.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {x y z f g h k : Tm sig n m} {σ : TSub sig n m l}
  {s t : Point sig n}

def identity (x : Tm sig n m) : Tm sig n m := .extLam line (x.ps .weaken)

def idEdge (a : HasType B Γ x A) : Edge B Γ A x x (identity x) :=
  let w := a.regular.ctx.wf
  edgeIntro a a (a.rebase (.enter w line))
    (.refl (a.rebase (.enter w lo))) (.refl (a.rebase (.enter w hi)))

def idBeta (a : HasType B Γ x A) (hs : Typed B.cube s interval) :
    TmEq B Γ (.eval (identity x) s) x A := by
  let w := a.regular.ctx.wf
  let d := homData a a
  let e := (endpoints a a).unique (a.rebase (.enter w boundary₁))
    (.refl (a.rebase (.enter w lo))) (.refl (a.rebase (.enter w hi)))
  have q := Derivation.extBeta d.inclusion d.ctx d.family d.boundary (a.rebase (.enter w line)) e
    hs ⟨w, .truth⟩
  simp only [Ty.ps_comp, Tm.ps_comp, PSub.weaken_single, Ty.ps_id, Tm.ps_id] at q
  exact q

theorem identity_ps {j : Nat} (x : Tm sig n m) (ρ : PSub sig n j) :
    (identity x).ps ρ = identity (x.ps ρ) := by
  simp only [identity, Tm.ps, Tm.ps_comp, PSub.weaken_lift]

def firstDegeneracy (f : Tm sig n m) : Tm sig n m :=
  .extLam triangle (.eval (f.ps .weaken) fstP)

def secondDegeneracy (f : Tm sig n m) : Tm sig n m :=
  .extLam triangle (.eval (f.ps .weaken) sndP)

def leftTriangle (u : Edge B Γ A x y f) :
    HasType B Γ (firstDegeneracy f) (hom₂ A f (identity y) f) := by
  let i := idEdge u.tgt
  let a := (u.enter triangle).eval (.fst (.var 0))
  let w := u.src.regular.ctx.wf
  let r := (u.enter east).finish (.fst (.var 0)) (genericMember w east)
  have e := (idBeta (u.enter east).tgt (s := sndP) (.snd (.var 0))).sym
  rw [← identity_ps] at e
  let p := (horn u i).unique ((u.enter horn₂₁).eval (.fst (.var 0))) (r.trans e)
    (.refl ((u.enter south).eval (.fst (.var 0))))
  exact (triangleData u i u).intro a ((boundary u i u).unique (a.restrict w rimIn)
    (.refl ((u.enter diagonal).eval (.fst (.var 0)))) p)

def rightTriangle (u : Edge B Γ A x y f) :
    HasType B Γ (secondDegeneracy f) (hom₂ A (identity x) f f) := by
  let i := idEdge u.src
  let a := (u.enter triangle).eval (.snd (.var 0))
  let w := u.src.regular.ctx.wf
  let r := (u.enter south).start (.snd (.var 0)) (genericMember w south)
  have e := (idBeta (u.enter south).src (s := fstP) (.fst (.var 0))).sym
  rw [← identity_ps] at e
  let p := (horn i u).unique ((u.enter horn₂₁).eval (.snd (.var 0)))
    (.refl ((u.enter east).eval (.snd (.var 0)))) (r.trans e)
  let d := (u.enter diagonal).compare (.snd (.var 0)) (.fst (.var 0)) (genericMember w diagonal)
  exact (triangleData i u u).intro a ((boundary i u u).unique (a.restrict w rimIn) d p)

/-- RS 5.8, id_y ∘ f = f. -/
def leftUnit (c : Witness B Γ (isSegal A)) (u : Edge B Γ A x y f) :
    Path B Γ (hom A x y) (specialize c u (idEdge u.tgt)).term.fst.fst f :=
  unique u (idEdge u.tgt) u (leftTriangle u) (specialize c u (idEdge u.tgt))

/-- RS 5.8, f ∘ id_x = f. -/
def rightUnit (c : Witness B Γ (isSegal A)) (u : Edge B Γ A x y f) :
    Path B Γ (hom A x y) (specialize c (idEdge u.src) u).term.fst.fst f :=
  unique (idEdge u.src) u u (rightTriangle u) (specialize c (idEdge u.src) u)

end RSTT.Simplicial.Segal
