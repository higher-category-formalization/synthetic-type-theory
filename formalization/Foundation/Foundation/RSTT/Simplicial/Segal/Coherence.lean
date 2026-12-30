import Foundation.RSTT.Simplicial.Segal.Variation

/-!
# The base calculation (5.18) and RS Proposition 5.16
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A : Ty sig n m} {x y z w f g h a b c d u v i j : Tm sig n m} {σ : TSub sig n m l}

namespace Spine.Typed
variable {S : Spine n m} {α p q r : Tm sig n m} (t : Typed B Γ S α)
include t

/-- Reduce both whiskerings at reflexivity. Only the last unit
calculation uses a path rather than a judgmental computation. -/
def routeBase (k : HasType B Γ r (.path S.long (S.right S.fg) d)) :
    Path B Γ (.path S.long (S.left S.gh) d)
      (S.route α S.fg S.gh d (.refl S.fg) (.refl S.gh) r)
      (.concat S.long (S.left S.gh) (S.right S.fg) d α r) := by
  let a := composeEdge t.segal t.first t.second
  let b := composeEdge t.segal t.second t.third
  let U := composition t.segal a t.third
  let V := composition t.segal t.first b
  let e := ((V.preRefl t.first.arrow b.arrow).backCongr).trans
    (V.apply t.first.arrow b.arrow).backBeta
  let i := (Derivation.concatCongr (.refl t.path) (U.postRefl a.arrow t.third.arrow)).trans
    t.path.concatBeta
  let h := Derivation.concatCongr e (Derivation.concatCongr i (.refl k))
  exact h.toPath.concat (t.path.concat k).concatLeft

end Spine.Typed

namespace Triple
variable (D : Triple B Γ A x y z w f g h a b u v c)
include D

def upperPath :=
  readCell D.segal D.first.diag D.last.side D.lineEdge D.upperTyped

def lowerPath :=
  readCell D.segal D.first.base D.last.diag D.lineEdge D.lowerTyped

/-- (s · r⁻¹) · r = s for the two paths read off the actual tetrahedron. -/
def cancel : Path B Γ (.path (hom A x w) (comp c x y w f b) (longEdge c f g h u v))
    (.concat (hom A x w) (comp c x y w f b) (comp c x z w a h)
      (longEdge c f g h u v) D.associate.term D.upperPath.1.term) D.lowerPath.1.term :=
  D.lowerPath.1.typed.cancelBack D.upperPath.1.typed

end Triple

namespace Coherence
variable (C : HasType B Γ c (isSegal A)) (F : Edge B Γ A x y f)
  (G : Edge B Γ A y z g) (H : Edge B Γ A z w h)
include C F G H

def typed : Spine.Typed B Γ ⟨A,c,x,y,z,w,f,g,h⟩ (associativity C F G H).term :=
  ⟨C,F,G,H,(associativity C F G H).typed⟩

def start : Witness B Γ ((Spine.mk A c x y z w f g h).start (associativity C F G H).term) := by
  let D := canonicalTriple C F G H
  let T := typed C F G H
  let U := D.upperPath
  let V := D.lowerPath
  let e := (T.routeBase U.1.typed).concat D.cancel
  let a := composeEdge C F G
  let b := composeEdge C G H
  let l := triangleMapTyped F b (composeEdge C F b) (composeCell C F b) D.lineEdge
  let i := (e.ap l).concat V.2
  let k := D.shell.moveLower i.reverse D.strictTetra.witness
  let L := asCellTyped C F b (T.routeTyped T.initialP T.initialQ U.1.typed)
  let j := (Shell.mk D.first D.last D.shell.upper L).moveUpper U.2.reverse k
  let R := asCellTyped C a H U.1.typed
  let p := triangleMapBeta F G a (composeCell C F G)
  let q := triangleMapBeta G H b (composeCell C G H)
  let y := (Shell.mk D.first D.last R L).moveFront p.sym.toPath j
  let Z := asCellTyped C F G T.initialP
  let z := (Shell.mk Z D.last R L).moveBack q.sym.toPath y
  exact T.reduceR T.initialP T.initialQ U.1.typed z

/-- Proposition 5.16. The horn consists of faces 3, 0, 1. The specified
face 2 is the image under 5.12 of the path in (5.17). -/
def theorem516 {p q r : Tm sig n m}
    (P : HasType B Γ p (.path (hom A x z) (comp c x y z f g) a))
    (Q : HasType B Γ q (.path (hom A y w) (comp c y z w g h) b))
    (R : HasType B Γ r (.path (hom A x w) (comp c x z w a h) d)) :
    Witness B Γ ((Spine.mk A c x y z w f g h).problem
      (associativity C F G H).term a b d p q r) :=
  (typed C F G H).solve (start C F G H) P Q R

end Coherence

end RSTT.Simplicial.Segal
