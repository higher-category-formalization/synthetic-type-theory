import Foundation.RSTT.Simplicial.Segal.Shuffle
import Foundation.RSTT.Simplicial.Segal.Faces

/-!
# The associator and its two triangles (RS 5.9)

On Δ³ the outer faces are the two input cells. The inner faces
(s,t,t) and (s,s,t) have the same long edge. Read each as a path
using 5.12, retaining the comparison with the original face for 5.16.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {x y z w f g h k a b c d : Tm sig n m} {σ : TSub sig n m l}
variable {s t r : Point sig n} {I : Cube sig} {K : Shape I}
variable {u v : Tm sig n m}

abbrev middleAt (c f g h u v : Tm sig n m) (s t r : Point sig (n+1)) : Tm sig (n+1) m :=
  middle (c.ps .weaken) (f.ps .weaken) (g.ps .weaken) (h.ps .weaken) (u.ps .weaken)
    (v.ps .weaken) s t r

def longEdge (c f g h u v : Tm sig n m) : Tm sig n m :=
  .extLam line (middleAt c f g h u v (.var 0) (.var 0) (.var 0))

theorem long_ps (c f g h u v : Tm sig n m) (ρ : PSub sig n l) :
    (longEdge c f g h u v).ps ρ =
      longEdge (c.ps ρ) (f.ps ρ) (g.ps ρ) (h.ps ρ) (u.ps ρ) (v.ps ρ) := by
  simp only [longEdge, Tm.ps, middleAt, middle_ps, Tm.ps_comp, PSub.weaken_lift]
  rfl

def lowerFace (c f g h u v : Tm sig n m) : Tm sig n m :=
  .extLam triangle (middleAt c f g h u v fstP sndP sndP)

def upperFace (c f g h u v : Tm sig n m) : Tm sig n m :=
  .extLam triangle (middleAt c f g h u v fstP fstP sndP)

namespace Triple
variable (d : Triple B Γ A x y z w f g h a b u v c)
include d

def lineBody : HasType (B.over line) (Γ.ps .weaken)
    (middleAt c f g h u v (.var 0) (.var 0) (.var 0)) (A.ps .weaken) :=
  (d.enter line).value (.var 0) (leRefl (.var 0))

def lineBoundary : TmEq (B.over boundary₁) (Γ.ps .weaken)
    (middleAt c f g h u v (.var 0) (.var 0) (.var 0))
    (ends (x.ps .weaken) (w.ps .weaken) (.var 0)) (A.ps .weaken) := by
  let W := d.segal.regular.ctx.wf
  refine (endpoints d.first.base.src d.last.side.tgt).unique
    ((d.enter boundary₁).value (.var 0) (leRefl (.var 0))) ?_ ?_
  · let i := genericMember (B := B) W lo
    let l := d.enter lo
    exact (l.low (leRefl (.var 0)) (.var 0) i.proof.symm).trans
      ((l.first.diagonalEq (.var 0)).trans (l.first.diag.start (.var 0) ⟨i.context, i.proof.symm⟩))
  · let i := genericMember (B := B) W hi
    let l := d.enter hi
    exact (l.high (.var 0) (leRefl (.var 0)) i.proof).trans
      ((l.last.diagonalEq (.var 0)).trans (l.last.diag.finish (.var 0) i))

def lineEdge : Edge B Γ A x w (longEdge c f g h u v) :=
  ⟨d.first.base.src, d.last.side.tgt,
    (homData d.first.base.src d.last.side.tgt).intro d.lineBody d.lineBoundary⟩

def longBeta (hs : Typed B.cube s interval) :
    TmEq B Γ (.eval (longEdge c f g h u v) s) (middle c f g h u v s s s) A := by
  let l := homData d.first.base.src d.last.side.tgt
  have e := Derivation.extBeta l.inclusion l.ctx l.family l.boundary d.lineBody
    d.lineBoundary hs ⟨l.ctx.wf, .truth⟩
  simp only [middleAt, middle_ps, Tm.ps_comp, Ty.ps_comp, PSub.weaken_single, Ty.ps_id,
    Tm.ps_id] at e
  exact e

def common : TmEq (B.over diagonal) (Γ.ps .weaken)
    (middleAt c f g h u v fstP fstP sndP)
    (atP (longEdge c f g h u v) fstP) (A.ps .weaken) := by
  let W := d.segal.regular.ctx.wf
  let p := genericMember (B := B) W diagonal
  let q := includeMember diagInTriangle (.var 0) p
  let i := d.enter diagonal
  let a : Typed (B.over diagonal).cube fstP interval := .fst (.var 0)
  have e := i.longBeta a
  rw [← long_ps] at e
  exact (i.compareEnds a q.proof (leRefl a) (.refl a) p.proof).trans e.sym

def lowerBody : HasType (B.over triangle) (Γ.ps .weaken)
    (middleAt c f g h u v fstP sndP sndP) (A.ps .weaken) :=
  (d.enter triangle).value (.snd (.var 0)) (genericMember d.segal.regular.ctx.wf triangle).proof

def upperBody : HasType (B.over triangle) (Γ.ps .weaken)
    (middleAt c f g h u v fstP fstP sndP) (A.ps .weaken) :=
  (d.enter triangle).value (.fst (.var 0)) (genericMember d.segal.regular.ctx.wf triangle).proof


def lowerBoundary : TmEq (B.over rim) (Γ.ps .weaken)
    (middleAt c f g h u v fstP sndP sndP)
    (frame f b (longEdge c f g h u v)) (A.ps .weaken) := by
  let W := d.segal.regular.ctx.wf
  let i := (d.lowerBody.restrict W rimIn)
  refine (boundary d.first.base d.last.diag d.lineEdge).unique i ?_
    ((horn d.first.base d.last.diag).unique (i.restrict W (.unionRight diagonal horn₂₁)) ?_ ?_)
  · let p := genericMember (B := B) W diagonal
    exact ((d.enter diagonal).compareParameter (.snd (.var 0)) (.fst (.var 0))
      (includeMember (B := B.over diagonal) diagInTriangle (.var 0) p).proof p.proof).trans d.common
  · let p := genericMember (B := B) W east
    let q := d.enter east
    exact (q.high (.fst (.var 0)) (leRefl (.snd (.var 0))) p.proof).trans
      (q.last.diagonalEq (.snd (.var 0)))
  · let p := genericMember (B := B) W south
    let q := d.enter south
    let ts := includeMember horn₂₁InSimplex (.var 0)
      (includeMember (.unionRight east south) (.var 0) p)
    exact (q.low ts.proof (.snd (.var 0)) p.proof).trans
      (q.first.bottom (.fst (.var 0)) (.snd (.var 0)) p.proof)

def upperBoundary : TmEq (B.over rim) (Γ.ps .weaken)
    (middleAt c f g h u v fstP fstP sndP)
    (frame a h (longEdge c f g h u v)) (A.ps .weaken) := by
  let W := d.segal.regular.ctx.wf
  let i := d.upperBody.restrict W rimIn
  refine (boundary d.first.diag d.last.side d.lineEdge).unique i d.common
    ((horn d.first.diag d.last.side).unique (i.restrict W (.unionRight diagonal horn₂₁)) ?_ ?_)
  · let p := genericMember (B := B) W east
    let q := d.enter east
    let ts := includeMember horn₂₁InSimplex (.var 0)
      (includeMember (.unionLeft east south) (.var 0) p)
    exact (q.high (.fst (.var 0)) ts.proof p.proof).trans
      (q.last.right (.fst (.var 0)) (.snd (.var 0)) p.proof)
  · let p := genericMember (B := B) W south
    let q := d.enter south
    exact (q.low (leRefl (.fst (.var 0))) (.snd (.var 0)) p.proof).trans
      (q.first.diagonalEq (.fst (.var 0)))

def lowerTyped : HasType B Γ (lowerFace c f g h u v) (hom₂ A f b (longEdge c f g h u v)) :=
  (triangleData d.first.base d.last.diag d.lineEdge).intro d.lowerBody d.lowerBoundary

def upperTyped : HasType B Γ (upperFace c f g h u v) (hom₂ A a h (longEdge c f g h u v)) :=
  (triangleData d.first.diag d.last.side d.lineEdge).intro d.upperBody d.upperBoundary

def associate : Path B Γ (hom A x w) (comp c x y w f b) (comp c x z w a h) :=
  let l := readCell d.segal d.first.base d.last.diag d.lineEdge d.lowerTyped
  let r := readCell d.segal d.first.diag d.last.side d.lineEdge d.upperTyped
  l.1.concat r.1.reverse


open PrismRetract (triple)

/-- Four restriction equations for the same tetrahedron. -/
def face0 (ts : Deriv theory B.cube B.faces (le t s)) :
    TmEq B Γ (.eval (tetra c f g h u v) (triple one s t)) (.eval v (.pair s t)) A :=
  (d.tetraBeta ts (upper (leSides ts.form).2)).trans (d.high typedOne ts (.refl typedOne))

def face3 (ts : Deriv theory B.cube B.faces (le t s)) :
    TmEq B Γ (.eval (tetra c f g h u v) (triple s t zero)) (.eval u (.pair s t)) A :=
  (d.tetraBeta (lower (leSides ts.form).1) ts).trans (d.low ts typedZero (.refl typedZero))

def face1 (ts : Deriv theory B.cube B.faces (le t s)) :
    TmEq B Γ (.eval (tetra c f g h u v) (triple s s t))
      (.eval (upperFace c f g h u v) (.pair s t)) A := by
  let l := triangleData d.first.diag d.last.side d.lineEdge
  let hs := (leSides ts.form).2
  let ht := (leSides ts.form).1
  let p := triangleMember (B := B) l.ctx.wf ts
  have e := Derivation.extBeta l.inclusion l.ctx l.family l.boundary d.upperBody
    d.upperBoundary (.pair hs ht) p
  simp only [middleAt, middle_ps, Tm.ps_comp, Ty.ps_comp, PSub.weaken_single, Ty.ps_id,
    Tm.ps_id] at e
  let a := d.compareEnds (.fst (.pair hs ht)) p.proof ts (.betaFst hs ht) (.betaSnd hs ht)
  let j := d.compareParameter (.fst (.pair hs ht)) hs ts (.betaFst hs ht)
  exact (d.tetraBeta ts (leRefl hs)).trans ((e.trans (a.trans j)).sym)

def face2 (ts : Deriv theory B.cube B.faces (le t s)) :
    TmEq B Γ (.eval (tetra c f g h u v) (triple s t t))
      (.eval (lowerFace c f g h u v) (.pair s t)) A := by
  let l := triangleData d.first.base d.last.diag d.lineEdge
  let hs := (leSides ts.form).2
  let ht := (leSides ts.form).1
  let p := triangleMember (B := B) l.ctx.wf ts
  have e := Derivation.extBeta l.inclusion l.ctx l.family l.boundary d.lowerBody
    d.lowerBoundary (.pair hs ht) p
  simp only [middleAt, middle_ps, Tm.ps_comp, Ty.ps_comp, PSub.weaken_single, Ty.ps_id,
    Tm.ps_id] at e
  let a := d.compareEnds (.snd (.pair hs ht)) p.proof ts (.betaFst hs ht) (.betaSnd hs ht)
  let j := d.compareParameter (.snd (.pair hs ht)) ht ts (.betaSnd hs ht)
  exact (d.tetraBeta (leRefl ht) ts).trans ((e.trans (a.trans j)).sym)

end Triple

def canonicalTriple (q : HasType B Γ c (isSegal A))
    (i : Edge B Γ A x y f) (j : Edge B Γ A y z g) (l : Edge B Γ A z w h) :
    Triple B Γ A x y z w f g h (comp c x y z f g) (comp c y z w g h)
      (cell c x y z f g) (cell c y z w g h) c :=
  ⟨chosenCell q i j, chosenCell q j l, q⟩

/-- Proposition 5.9. The associator goes from (h ∘ g) ∘ f to h ∘ (g ∘ f). -/
def associativity (q : HasType B Γ c (isSegal A))
    (i : Edge B Γ A x y f) (j : Edge B Γ A y z g) (l : Edge B Γ A z w h) :
    Path B Γ (hom A x w) (comp c x y w f (comp c y z w g h))
      (comp c x z w (comp c x y z f g) h) :=
  (canonicalTriple q i j l).associate

end RSTT.Simplicial.Segal
