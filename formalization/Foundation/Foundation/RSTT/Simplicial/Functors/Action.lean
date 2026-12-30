import Foundation.RSTT.Simplicial.Segal.Faces
import Foundation.RSTT.Simplicial.Segal.Triangles

/-!
# Actions on edges and triangles

Both postcomposition and evaluation respect the three restrictions
of a triangle. The small interface below only asks for congruence
under one point binder and substitution for that variable.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A D E : Ty sig n m} {x y z f g h a b c d u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {p : Point sig (n+1)}

structure DiagramAction (B : Base (Language.mk theory decls) n) (Γ : Ctx sig n m) (A D : Ty sig n m) where
  obj : Tm sig n m → Tm sig n m
  act : Tm sig (n+1) m → Tm sig (n+1) m
  typed : ∀ {x}, HasType B Γ x A → HasType B Γ (obj x) D
  congr : ∀ {I : Cube sig} (K : Shape I) {t r},
    TmEq (B.over K) (Γ.ps .weaken) t r (A.ps .weaken) →
    TmEq (B.over K) (Γ.ps .weaken) (act t) (act r) (D.ps .weaken)
  weak : ∀ x : Tm sig n m, act (x.ps .weaken) = (obj x).ps .weaken
  change : ∀ t p, (act t).ps (changePoint p) = act (t.ps (changePoint p))

def triangleIntro {t : Tm sig (n+1) m}
    (l : Edge B Γ A x y f) (r : Edge B Γ A y z g) (s : Edge B Γ A x z h)
    (e : HasType (B.over triangle) (Γ.ps .weaken) t (A.ps .weaken))
    (a : TmEq (B.over diagonal) (Γ.ps .weaken) t (atP h fstP) (A.ps .weaken))
    (b : TmEq (B.over east) (Γ.ps .weaken) t (atP g sndP) (A.ps .weaken))
    (c : TmEq (B.over south) (Γ.ps .weaken) t (atP f fstP) (A.ps .weaken)) :
    TwoCell B Γ A x y z f g h (.extLam triangle t) :=
  let w := l.src.regular.ctx.wf
  let i := e.restrict w rimIn
  ⟨l,r,s,(triangleData l r s).intro e ((boundary l r s).unique i a
    ((horn l r).unique (i.restrict w (.unionRight diagonal horn₂₁)) b c))⟩

namespace DiagramAction
variable (L : DiagramAction B Γ A D)

def map (K : Shape I) (f : Tm sig n m) := Tm.extLam K (L.act f.openSection)

def localTerm {t : Tm sig (n+1) m} (K : Shape I)
    (u : HasType (B.over K) (Γ.ps .weaken) t (A.ps .weaken)) :
    HasType (B.over K) (Γ.ps .weaken) (L.act t) (D.ps .weaken) :=
  (L.congr K (.refl u)).regular.out.2.1

def endsEq (F : Edge B Γ A x y f) :
    TmEq (B.over boundary₁) (Γ.ps .weaken) (L.act f.openSection)
      (ends ((L.obj x).ps .weaken) ((L.obj y).ps .weaken) (.var 0)) (D.ps .weaken) := by
  let w := F.src.regular.ctx.wf
  let t := L.localTerm line F.arrow.openSection
  refine (endpoints (L.typed F.src) (L.typed F.tgt)).unique
    (t.restrict w (homData F.src F.tgt).inclusion) ?_ ?_
  · let a := genericMember (B := B) w lo
    rw [← L.weak]
    exact L.congr lo ((F.enter lo).start (.var 0) ⟨a.context,a.proof.symm⟩)
  · rw [← L.weak]
    exact L.congr hi ((F.enter hi).finish (.var 0) (genericMember w hi))

def edge (F : Edge B Γ A x y f) : Edge B Γ D (L.obj x) (L.obj y) (L.map line f) :=
  let u := L.typed F.src
  let v := L.typed F.tgt
  ⟨u,v,(homData u v).intro (L.localTerm line F.arrow.openSection) (L.endsEq F)⟩

def atEdge (F : Edge B Γ A x y f) (t : Typed (B.over K).cube p interval) :
    TmEq (B.over K) (Γ.ps .weaken) (atP (L.map line f) p) (L.act (atP f p)) (D.ps .weaken) := by
  let w := F.src.regular.ctx.wf
  let e := (homData (L.typed F.src) (L.typed F.tgt)).openIntro
    (L.localTerm line F.arrow.openSection) (L.endsEq F)
  have z := faceEq w e t ⟨(genericMember w K).context,.truth⟩
  rw [open_change, L.change, open_change] at z
  exact z

def onIdentity (q : HasType B Γ x A) :
    TmEq B Γ (L.map line (identity x)) (identity (L.obj x)) (hom D (L.obj x) (L.obj x)) := by
  have t := L.congr line (idBeta (q.rebase (.enter q.regular.ctx.wf line)) (.var 0))
  rw [← identity_ps, L.weak] at t
  exact (homData (L.typed q) (L.typed q)).congr t (L.endsEq (idEdge q))

def two (T : TwoCell B Γ A x y z f g h k) :
    TwoCell B Γ D (L.obj x) (L.obj y) (L.obj z)
      (L.map line f) (L.map line g) (L.map line h) (L.map triangle k) := by
  let w := T.base.src.regular.ctx.wf
  let e := T.triangle.openBoundary w
  let d := boundary T.base T.side T.diag
  let r := (e.restrict w (.unionRight diagonal horn₂₁)).trans d.second
  let b := horn T.base T.side
  refine triangleIntro (L.edge T.base) (L.edge T.side) (L.edge T.diag)
    (L.localTerm triangle T.triangle.openSection) ?_ ?_ ?_
  · exact (L.congr diagonal ((e.restrict w (.unionLeft diagonal horn₂₁)).trans d.first)).trans
      (L.atEdge T.diag (.fst (.var 0))).sym
  · exact (L.congr east ((r.restrict w (.unionLeft east south)).trans b.first)).trans
      (L.atEdge T.side (.snd (.var 0))).sym
  · exact (L.congr south ((r.restrict w (.unionRight east south)).trans b.second)).trans
      (L.atEdge T.base (.fst (.var 0))).sym

def preserves (C : HasType B Γ c (isSegal A)) (U : HasType B Γ u (isSegal D))
    (F : Edge B Γ A x y f) (G : Edge B Γ A y z g) :
    Path B Γ (hom D (L.obj x) (L.obj z))
      (comp u (L.obj x) (L.obj y) (L.obj z) (L.map line f) (L.map line g))
      (L.map line (comp c x y z f g)) :=
  let t := L.two (chosenCell C F G)
  unique t.base t.side t.diag t.triangle (specialize U.witness t.base t.side)

end DiagramAction
end RSTT.Simplicial.Segal
