import Foundation.RSTT.Simplicial.Covariant.RepresentableSquare

/-! Cutting a lift along the diagonal. Neither triangle needs a Segal assumption. -/
namespace RSTT.Simplicial.Segal.Representable

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {x y z f g h k a b c d u v r : Tm sig n m} {σ : TSub sig n m l}
  {s t : Point sig n} {I : Cube sig} {K : Shape I}

namespace SquareLift
variable (L : SquareLift B Γ A x y z f g d)
include L

def slide (ht : Typed B.cube t interval) {p q : Point sig n}
    (hp : Typed B.cube p interval) (hq : Typed B.cube q interval) (e : Holds B (.eq p q)) :
    TmEq B Γ (run d t p) (run d t q) A := by
  have a := Derivation.evalEq (L.row_eq hp hq e) ht ⟨e.context,.truth⟩
  rw [Ty.ps_comp, PSub.weaken_single, Ty.ps_id] at a
  exact a

def lowerFace : HasType B Γ (below d) (hom₂ A f g (diag d)) := by
  let w := L.first.src.regular.ctx.wf
  let i := (L.enter east).row (t := sndP) (.snd (.var 0))
  let j := (L.enter south).bottom (.fst (.var 0)) (.snd (.var 0)) (genericMember w south)
  let a := (L.enter triangle).value (.fst (.var 0)) (.snd (.var 0))
  let p := (horn L.first L.second).unique
    ((L.enter horn₂₁).value (.fst (.var 0)) (.snd (.var 0)))
    (i.finish (.fst (.var 0)) (genericMember w east)) j
  let b := (L.enter diagonal).slide (.fst (.var 0)) (.snd (.var 0)) (.fst (.var 0))
    (genericMember w diagonal)
  have e := (L.enter diagonal).diagBeta (s := fstP) (.fst (.var 0))
  rw [← diag_ps] at e
  exact (triangleData L.first L.second L.across).intro a
    ((boundary L.first L.second L.across).unique (a.restrict w rimIn) (b.trans e.sym) p)

def upperFace : HasType B Γ (above d) (hom₂ A (identity x) (top d) (diag d)) := by
  let w := L.first.src.regular.ctx.wf
  let i := (L.enter east).slide (.snd (.var 0)) (.fst (.var 0)) typedOne (genericMember w east)
  let j := ((L.enter south).row (t := fstP) (.fst (.var 0))).start (.snd (.var 0))
    (genericMember w south)
  have u := idBeta (L.enter south).first.src (s := fstP) (.fst (.var 0))
  rw [← identity_ps] at u
  let a := (L.enter triangle).value (.snd (.var 0)) (.fst (.var 0))
  let p := (horn (idEdge L.first.src) L.high).unique
    ((L.enter horn₂₁).value (.snd (.var 0)) (.fst (.var 0))) i (j.trans u.sym)
  let b := ((L.enter diagonal).row (t := fstP) (.fst (.var 0))).compare
    (.snd (.var 0)) (.fst (.var 0)) (genericMember w diagonal)
  have e := (L.enter diagonal).diagBeta (s := fstP) (.fst (.var 0))
  rw [← diag_ps] at e
  exact (triangleData (idEdge L.first.src) L.high L.across).intro a
    ((boundary (idEdge L.first.src) L.high L.across).unique (a.restrict w rimIn) (b.trans e.sym) p)

def cut : HasType B Γ (.pair (diag d) (below d)) (composites A x z f g) :=
  Segal.pair L.first L.second L.across L.lowerFace

def compareTop (S : Witness B Γ (isSegal A)) : Path B Γ (hom A x z) (top d) (diag d) :=
  ((theorem510 S L.high L.across).preimage L.upperFace).1

/-- The diagonal may be replaced by the top using the upper triangle. -/
def topCell (S : Witness B Γ (isSegal A)) : Witness B Γ (hom₂ A f g (top d)) := by
  rw [← triangles_inst]
  exact ((triangleFamily L.first L.second).transport (L.compareTop S).reverse.typed
    (by rw [triangles_inst]; exact L.lowerFace)).witness

end SquareLift
/-- RS 8.14. A supplied lift with named endpoint witnesses a composition.
The Segal hypothesis is used to compare the top and the diagonal. -/
def fromOver (S : Witness B Γ (isSegal A)) (U : Edge B Γ A x y f) (V : Edge B Γ A y z g)
    (H : Edge B Γ A x z h)
    (e : HasType B Γ d (overHom (through (outgoing A x) g.openSection) f h)) :
    Witness B Γ (hom₂ A f g h) := by
  rw [through_outgoing] at e
  let P := startData U V
  have q : HasType B Γ d ((toTarget (rows A x g) f).sub (TSub.one h)) := by
    rw [toTarget_inst]; exact e
  let r := Derivation.pair P.target P.family H.arrow q
  let L := SquareLift.mk U V (P.forgetTyped r)
  let p := (Derivation.fstBeta P.target P.family H.arrow q).sym.trans (P.recover r)
  let a := p.toPath.concat (L.compareTop S)
  rw [← triangles_inst]
  exact ((triangleFamily U V).transport a.reverse.typed
    (by rw [triangles_inst]; exact L.lowerFace)).witness

end RSTT.Simplicial.Segal.Representable
