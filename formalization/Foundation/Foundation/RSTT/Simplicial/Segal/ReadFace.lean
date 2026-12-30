import Foundation.RSTT.Simplicial.Segal.Coherence

/-!
# Reading face 2 of a tetrahedral horn filler

We work on the presentation of Λ³₂ used in Shell. The comparison with
the recursive horn only enters when proving contractibility. The given
fourth face of the shell supplies the edge data but is never prescribed
in the input to read.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary
open PrismRetract (triple)

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A : Ty sig n m} {x y z w f g h a b c d u v i j k : Tm sig n m} {σ : TSub sig n m l}

namespace Shell

def partialFill (A : Ty sig n m) (u v i : Tm sig n m) :=
  Ty.ext horn32 (simplex 3) (A.ps .weaken) (threeFaces u v i)

theorem partialFill_sub (A : Ty sig n m) (u v i : Tm sig n m) (σ : TSub sig n m l) :
    (partialFill A u v i).sub σ = partialFill (A.sub σ) (u.sub σ) (v.sub σ) (i.sub σ) := by
  simp only [partialFill, threeFaces, baseFaces, paste, Ty.sub, Tm.sub, Ty.mixed, Tm.mixed]

def dup (p : Point sig n) := triple p.fst p.snd p.snd

theorem dupTyped {Ξ : CubeCtx sig n} {p : Point sig n}
    (hp : Typed Ξ p (power 2)) : Typed Ξ (dup p) (power 3) :=
  .pair (.pair hp.fst hp.snd) hp.snd

def dupCoords {p : Point sig n} (hp : Typed B.cube p (power 2)) :
    PrismRetract.Coordinates B p.fst p.snd p.snd :=
  PrismRetract.coordinates hp.fst hp.snd hp.snd

def dupFace {p : Point sig n} (hp : Typed B.cube p (power 2))
    (a : Holds B (triangle.atPoint p)) : Holds B ((face 3 2).atPoint (dup p)) :=
  let e := dupCoords (B := B) hp
  ⟨a.context, .conj (PrismRetract.member (B := B) a.context (leRefl hp.snd) a.proof).proof
    (.trans e.third e.second.symm)⟩

def read (k : Tm sig n m) := Tm.extLam triangle (atP k (dup (.var 0)))

theorem read_sub (k : Tm sig n m) (σ : TSub sig n m l) :
    (read k).sub σ = read (k.sub σ) := by simp only [read, atP, Tm.sub, Tm.mixed]

variable {K : Shape (power 2)}

def dupOn (w : WF B.cube B.faces) (q : Shape.Inclusion theory K triangle) :
    Holds (B.over K) ((face 3 2).atPoint (dup (.var 0))) :=
  dupFace (.var 0) (includeMember q (.var 0) (genericMember w K))

def readBody (e : HasType B Γ k (partialFill A u v i)) :
    HasType (B.over triangle) (Γ.ps .weaken) (atP k (dup (.var 0))) (A.ps .weaken) := by
  let W := e.regular.ctx.wf
  have t := onFace W e.openSection (dupTyped (.var 0))
    (includeMember (faceInSimplex 3 2) (dupTyped (.var 0)) (dupOn W (.refl triangle)))
  rw [open_change] at t
  exact t

def readValue {U : Shape (power 3)} {q : Tm sig (n+1) m}
    (W : WF B.cube B.faces)
    (e : TmEq (B.over U) (Γ.ps .weaken) k.openSection q (A.ps .weaken))
    (a : Holds (B.over K) (U.atPoint (dup (.var 0)))) :
    TmEq (B.over K) (Γ.ps .weaken) (atP k (dup (.var 0)))
      (q.ps (changePoint (dup (.var 0)))) (A.ps .weaken) := by
  have t := faceEq W e (dupTyped (.var 0)) a
  rw [open_change] at t
  exact t

/-- Replace the projected pair of coordinates by the actual two
coordinates of the variable. Both sides lie in the triangle. -/
def project {p q : Point sig n} (C : TwoCell B Γ A x y z f g h u)
    (t : Typed B.cube p (power 2)) (a : Holds B (triangle.atPoint p))
    (r : Deriv theory B.cube B.faces (.eq q p)) :
    TmEq B Γ (.eval u q) (.eval u (.pair p.fst p.snd)) A := by
  let l := r.symm.rightTyped t
  have e := C.triangle.evalPointEq l (.pair t.fst t.snd)
    ⟨a.context, triangle.transport t r.symm a.proof⟩ (triangleMember a.context a.proof)
    ⟨a.context, .trans r (.eta t)⟩
  rw [Ty.ps_comp, PSub.weaken_single, Ty.ps_id] at e
  exact e

variable (D : Shell B Γ A x y z w f g h a b d u v i j)
include D

def partialData : ExtensionData B Γ horn32 (simplex 3) (A.ps .weaken) (threeFaces u v i) :=
  let o := D.front.base.src.regular
  ⟨hornSame.forward.trans (hornInSimplex 3 2), o.ctx, o.out.rebase (.enter o.ctx.wf _),
    D.hornPatch.typed⟩

def readBoundary (e : HasType B Γ k (partialFill A u v i)) :
    TmEq (B.over rim) (Γ.ps .weaken) (atP k (dup (.var 0))) (frame f b d) (A.ps .weaken) := by
  let W := e.regular.ctx.wf
  let T := (readBody e).restrict W rimIn
  let V := D.lower
  let o := e.openBoundary W
  let q := (o.restrict W (.unionRight _ _)).trans D.hornPatch.second
  refine (boundary V.base V.side V.diag).unique T ?_
    ((horn V.base V.side).unique (T.restrict W (.unionRight diagonal horn₂₁)) ?_ ?_)
  · let a := genericMember (B := B) W diagonal
    let t := includeMember diagInTriangle (.var 0) a
    let p : Typed (B.over diagonal).cube (.var 0) (power 2) := .var 0
    let z := dupCoords (B := B.over diagonal) p
    let h := dupFace p t
    have r := readValue (K := diagonal) W
      ((o.restrict W (.unionLeft _ _)).trans D.hornPatch.first)
      ⟨a.context, .conj h.proof.left (.trans z.second (.trans a.proof z.first.symm))⟩
    rw [Tm.ps, Tm.ps_comp, weak_change] at r
    let C := D.upper.enter diagonal
    exact r.trans ((project C p t (.trans (.pairCongr (dupTyped p).fst.fst
      (dupTyped p).snd z.first z.third) (.symm (.eta p)))).trans (C.diagOn p.snd a.proof))
  · let a := genericMember (B := B) W east
    let t := includeMember horn₂₁InSimplex (.var 0) (includeMember (.unionLeft east south) (.var 0) a)
    let p : Typed (B.over east).cube (.var 0) (power 2) := .var 0
    let z := dupCoords (B := B.over east) p
    let h := dupFace p t
    have r := readValue (K := east) W ((q.restrict W (.unionRight _ _)).trans D.outerPatch.second)
      ⟨a.context, .conj h.proof.left (.trans z.first a.proof)⟩
    rw [Tm.ps, Tm.ps_comp, weak_change] at r
    let C := D.back.enter east
    have v := C.triangle.evalPointEq (.pair (dupTyped p).fst.snd (dupTyped p).snd)
      (.pair p.snd p.snd) (triangleMember a.context h.proof.left.left)
      (triangleMember a.context (leRefl p.snd))
      ⟨a.context, .pairCongr (dupTyped p).fst.snd (dupTyped p).snd z.second z.third⟩
    rw [Ty.ps_comp, PSub.weaken_single, Ty.ps_id] at v
    exact r.trans (v.trans (C.diagonalEq p.snd))
  · let a := genericMember (B := B) W south
    let t := includeMember horn₂₁InSimplex (.var 0) (includeMember (.unionRight east south) (.var 0) a)
    let p : Typed (B.over south).cube (.var 0) (power 2) := .var 0
    let z := dupCoords (B := B.over south) p
    let h := dupFace p t
    have r := readValue (K := south) W ((q.restrict W (.unionLeft _ _)).trans D.outerPatch.first)
      ⟨a.context, .conj h.proof.left (.symm (.trans z.third a.proof))⟩
    rw [Tm.ps, Tm.ps_comp, weak_change] at r
    let C := D.front.enter south
    exact r.trans ((project C p t (.trans (.pairCongr (dupTyped p).fst.fst
      (dupTyped p).fst.snd z.first z.second) (.symm (.eta p)))).trans (C.bottom p.fst p.snd a.proof))

def readCell (e : HasType B Γ k (partialFill A u v i)) : TwoCell B Γ A x y w f b d (read k) :=
  D.lower.withTriangle ((triangleData D.lower.base D.lower.side D.lower.diag).intro
    (readBody e) (D.readBoundary e))

end Shell
end RSTT.Simplicial.Segal
