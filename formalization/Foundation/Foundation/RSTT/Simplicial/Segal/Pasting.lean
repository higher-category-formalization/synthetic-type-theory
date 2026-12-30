import Foundation.RSTT.Simplicial.Segal.Arrow

/-!
# Boundaries of 1- and 2-simplices

Pasting uses the actual guards of the two faces. The chosen expression
for the triangle boundary is the diagonal union the inner horn.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {x y z f g h k : Tm sig n m} {σ : TSub sig n m l}
  {s t : Point sig n}

variable {I : Cube sig} {U V : Shape I} {u v b : Tm sig (n+1) m}

def paste (U V : Shape I) (u v : Tm sig (n+1) m) : Tm sig (n+1) m :=
  .glue (U.atPoint (.var 0)) (V.atPoint (.var 0)) u v

structure Patch (B : Base (Language.mk theory decls) n) (Γ : Ctx sig n m) (A : Ty sig n m)
    {I : Cube sig} (U V : Shape I) (u v : Tm sig (n+1) m) where
  type : IsType B Γ A
  left : HasType (B.over U) (Γ.ps .weaken) u (A.ps .weaken)
  right : HasType (B.over V) (Γ.ps .weaken) v (A.ps .weaken)
  overlap : TmEq (B.over (U.inter V)) (Γ.ps .weaken) u v (A.ps .weaken)

namespace Patch
variable (r : Patch B Γ A U V u v)
include r

def typed : HasType (B.over (U.union V)) (Γ.ps .weaken) (paste U V u v) (A.ps .weaken) :=
  let w := r.type.regular.ctx.wf
  let W := U.union V
  .glue (genericMember w W) (r.type.rebase (.enter w W)) (overBranch W w r.left)
    (overBranch W w r.right) (overBranch W w r.overlap)

def first : TmEq (B.over U) (Γ.ps .weaken) (paste U V u v) u (A.ps .weaken) :=
  let w := r.type.regular.ctx.wf
  let d := genericMember (B := B) w U
  .betaL d (includeMember (.unionLeft U V) (.var 0) d) r.left.regular.out
    (overBranch U w r.left) (overBranch U w r.right) (overBranch U w r.overlap)

def second : TmEq (B.over V) (Γ.ps .weaken) (paste U V u v) v (A.ps .weaken) :=
  let w := r.type.regular.ctx.wf
  let d := genericMember (B := B) w V
  .betaR d (includeMember (.unionRight U V) (.var 0) d) r.right.regular.out
    (overBranch V w r.left) (overBranch V w r.right) (overBranch V w r.overlap)

def unique (t : HasType (B.over (U.union V)) (Γ.ps .weaken) b (A.ps .weaken))
    (i : TmEq (B.over U) (Γ.ps .weaken) b u (A.ps .weaken))
    (j : TmEq (B.over V) (Γ.ps .weaken) b v (A.ps .weaken)) :
    TmEq (B.over (U.union V)) (Γ.ps .weaken) b (paste U V u v) (A.ps .weaken) :=
  let w := r.type.regular.ctx.wf
  let W := U.union V
  .localEq (genericMember w W) t r.typed (overBranch W w (i.trans r.first.sym))
    (overBranch W w (j.trans r.second.sym))

end Patch

abbrev lo : Shape interval := ⟨.eq zero (.var 0), .eq typedZero (.var 0)⟩
abbrev hi : Shape interval := ⟨.eq (.var 0) one, .eq (.var 0) typedOne⟩
abbrev east : Shape (power 2) := ⟨.eq Square.s one, .eq Square.hs typedOne⟩
abbrev south : Shape (power 2) := ⟨.eq Square.t zero, .eq Square.ht typedZero⟩
abbrev rim := diagonal.union horn₂₁

/-- Exchange the order of the summands explicitly. No conversion
between definitionally different shape presentations is assumed. -/
def rimSame : Shape.Same theory rim boundary₂ :=
  ⟨(Shape.Inclusion.fromUnion (.unionRight horn₂₁ diagonal) (.unionLeft horn₂₁ diagonal)).trans
     boundary₂Decomposition.backward,
   boundary₂Decomposition.forward.trans
     (.fromUnion (.unionRight diagonal horn₂₁) (.unionLeft diagonal horn₂₁))⟩

def rimIn : Shape.Inclusion theory rim triangle := rimSame.forward.trans boundary₂InSimplex

def endpoints (u : HasType B Γ x A) (v : HasType B Γ y A) :
    Patch B Γ A lo hi (x.ps .weaken) (y.ps .weaken) :=
  let w := u.regular.ctx.wf
  let t := genericMember (B := B) w (lo.inter hi)
  let bot : Holds (B.over (lo.inter hi)) .bot :=
    ⟨t.context, distinct (.trans t.proof.left t.proof.right)⟩
  let r := BaseMap.enter (B := B) w (lo.inter hi)
  ⟨u.regular.out, u.rebase (.enter w lo), v.rebase (.enter w hi),
    .trans (.abortEq bot (u.rebase r)) (.sym (.abortEq bot (v.rebase r)))⟩

def edgeIntro (u : HasType B Γ x A) (v : HasType B Γ y A)
    (r : HasType (B.over line) (Γ.ps .weaken) b (A.ps .weaken))
    (i : TmEq (B.over lo) (Γ.ps .weaken) b (x.ps .weaken) (A.ps .weaken))
    (j : TmEq (B.over hi) (Γ.ps .weaken) b (y.ps .weaken) (A.ps .weaken)) :
    Edge B Γ A x y (.extLam line b) :=
  ⟨u, v, (homData u v).intro r ((endpoints u v).unique
    (r.restrict u.regular.ctx.wf (homData u v).inclusion) i j)⟩

abbrev fstP : Point sig (n+1) := .fst (.var 0)
abbrev sndP : Point sig (n+1) := .snd (.var 0)

def elbow (f g : Tm sig n m) : Tm sig (n+1) m :=
  paste east south (.eval (g.ps .weaken) sndP) (.eval (f.ps .weaken) fstP)

def frame (f g h : Tm sig n m) : Tm sig (n+1) m :=
  paste diagonal horn₂₁ (.eval (h.ps .weaken) fstP) (elbow f g)

def horn (u : Edge B Γ A x y f) (v : Edge B Γ A y z g) :
    Patch B Γ A east south (.eval (g.ps .weaken) sndP) (.eval (f.ps .weaken) fstP) := by
  let w := u.src.regular.ctx.wf
  let K := east.inter south
  let d := genericMember (B := B) w K
  exact ⟨u.src.regular.out, (v.enter east).eval (.snd (.var 0)), (u.enter south).eval (.fst (.var 0)),
    ((v.enter K).start (.snd (.var 0)) ⟨d.context, d.proof.right⟩).trans
      ((u.enter K).finish (.fst (.var 0)) ⟨d.context, d.proof.left⟩).sym⟩

def boundary (u : Edge B Γ A x y f) (v : Edge B Γ A y z g) (r : Edge B Γ A x z h) :
    Patch B Γ A diagonal horn₂₁ (.eval (h.ps .weaken) fstP) (elbow f g) := by
  let w := u.src.regular.ctx.wf
  let K := diagonal.inter horn₂₁
  let e := genericMember (B := B) w K
  let a := (r.enter K).eval (.fst (.var 0))
  let l := (horn u v).typed.restrict w (.interRight diagonal horn₂₁)
  refine ⟨u.src.regular.out, (r.enter diagonal).eval (.fst (.var 0)), (horn u v).typed,
    .localEq (p := east.atPoint (.var 0)) (q := south.atPoint (.var 0))
      ⟨e.context, e.proof.right⟩ a l ?_ ?_⟩
  · let W := e.context.cons (east.atPoint_form (.var 0))
    let i : Holds ((B.over K).add (east.atPoint (.var 0))) (east.atPoint (.var 0)) := bySlot W .here
    let d : Holds ((B.over K).add (east.atPoint (.var 0))) (K.atPoint (.var 0)) :=
      bySlot W (.there .here)
    let R := (r.enter K).add (east.atPoint_form (.var 0))
    let V := (v.enter K).add (east.atPoint_form (.var 0))
    exact (R.finish (.fst (.var 0)) i).trans ((V.finish (.snd (.var 0))
      ⟨W, .trans d.proof.left i.proof⟩).sym.trans (overBranch K w (horn u v).first.sym))
  · let W := e.context.cons (south.atPoint_form (.var 0))
    let i : Holds ((B.over K).add (south.atPoint (.var 0))) (south.atPoint (.var 0)) := bySlot W .here
    let d : Holds ((B.over K).add (south.atPoint (.var 0))) (K.atPoint (.var 0)) :=
      bySlot W (.there .here)
    let R := (r.enter K).add (south.atPoint_form (.var 0))
    let U := (u.enter K).add (south.atPoint_form (.var 0))
    let j : Holds ((B.over K).add (south.atPoint (.var 0))) (.eq fstP zero) :=
      ⟨W, .trans d.proof.left.symm i.proof⟩
    exact (R.start (.fst (.var 0)) j).trans ((U.start (.fst (.var 0)) j).sym.trans
      (overBranch K w (horn u v).second.sym))

end RSTT.Simplicial.Segal
