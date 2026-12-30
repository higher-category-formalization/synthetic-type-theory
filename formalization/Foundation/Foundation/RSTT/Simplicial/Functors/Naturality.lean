import Foundation.RSTT.Simplicial.Functors.Pairing

/-!
# A square with its diagonal and the two composition witnesses

Use application for naturality (RS 6.6), and composition of functions
for horizontal composition and the Gray interchanger (§6.3).
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A D E : Ty sig n m} {x y z f g h a b c d u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {p : Point sig (n+1)}

def TwoCell.comparison (T : TwoCell B Γ A x y z f g h k) (C : HasType B Γ c (isSegal A)) :
    Path B Γ (hom A x z) (comp c x y z f g) h :=
  unique T.base T.side T.diag T.triangle (specialize C.witness T.base T.side)

namespace Pairing
variable (L : Pairing B Γ D A E)

def diag (a k : Tm sig n m) := Tm.extLam line (L.act a.openSection k.openSection)

def eval₂ (a k : Tm sig n m) (s t : Point sig (n+1)) :=
  L.act (atP a t) (atP k s)

variable (U : Edge B Γ D f g a) (V : Edge B Γ A x y k)

def value {s t : Point sig (n+1)} (hs : Typed (B.over K).cube s interval)
    (ht : Typed (B.over K).cube t interval) :
    HasType (B.over K) (Γ.ps .weaken) (L.eval₂ a k s t) (E.ps .weaken) :=
  (L.congr K (.refl ((U.enter K).eval ht)) (.refl ((V.enter K).eval hs))).regular.out.2.1

def atZero :
    TmEq (B.over lo) (Γ.ps .weaken) (L.act a.openSection k.openSection)
      ((L.op f x).ps .weaken) (E.ps .weaken) := by
  let e := genericMember (B := B) V.src.regular.ctx.wf lo
  let p : Holds (B.over lo) (.eq (.var 0) zero) := ⟨e.context,e.proof.symm⟩
  rw [← L.weak]
  exact L.congr lo ((U.enter lo).start (.var 0) p) ((V.enter lo).start (.var 0) p)

def atOne :
    TmEq (B.over hi) (Γ.ps .weaken) (L.act a.openSection k.openSection)
      ((L.op g y).ps .weaken) (E.ps .weaken) := by
  let e := genericMember (B := B) V.src.regular.ctx.wf hi
  rw [← L.weak]
  exact L.congr hi ((U.enter hi).finish (.var 0) e) ((V.enter hi).finish (.var 0) e)

def edge : Edge B Γ E (L.op f x) (L.op g y) (L.diag a k) :=
  edgeIntro (L.typed U.src V.src) (L.typed U.tgt V.tgt)
    (L.value U V (.var 0) (.var 0)) (L.atZero U V) (L.atOne U V)

def diagAt (hp : Typed (B.over K).cube p interval) :
    TmEq (B.over K) (Γ.ps .weaken) (atP (L.diag a k) p) (L.eval₂ a k p p) (E.ps .weaken) := by
  let l := L.typed U.src V.src
  let r := L.typed U.tgt V.tgt
  let w := l.regular.ctx.wf
  have b : HasType (B.over line) (Γ.ps .weaken) (L.act a.openSection k.openSection)
      (E.ps .weaken) := L.value U V (.var 0) (.var 0)
  let e := (homData l r).openIntro b ((endpoints l r).unique
    (b.restrict w (homData l r).inclusion) (L.atZero U V) (L.atOne U V))
  have t := faceEq w e hp ⟨(genericMember w K).context,.truth⟩
  rw [open_change, L.change, open_change, open_change] at t
  exact t

def lower : TwoCell B Γ E (L.op f x) (L.op f y) (L.op g y)
    ((L.left U.src).map line k) ((L.right V.tgt).map line a)
    (L.diag a k) (.extLam triangle (L.eval₂ a k fstP sndP)) := by
  let w := V.src.regular.ctx.wf
  refine triangleIntro ((L.left U.src).edge V) ((L.right V.tgt).edge U) (L.edge U V)
    (L.value U V (.fst (.var 0)) (.snd (.var 0))) ?_ ?_ ?_
  · let t := (U.enter diagonal).compare (.snd (.var 0)) (.fst (.var 0)) (genericMember w diagonal)
    exact (L.congr diagonal t (.refl ((V.enter diagonal).eval (.fst (.var 0))))).trans
      (L.diagAt U V (.fst (.var 0))).sym
  · let t := (U.enter east).eval (.snd (.var 0))
    exact (L.congr east (.refl t) ((V.enter east).finish (.fst (.var 0)) (genericMember w east))).trans
      ((L.right V.tgt).atEdge U (.snd (.var 0))).sym
  · let t := (U.enter south).start (.snd (.var 0)) (genericMember w south)
    exact (L.congr south t (.refl ((V.enter south).eval (.fst (.var 0))))).trans
      ((L.left U.src).atEdge V (.fst (.var 0))).sym

def upper : TwoCell B Γ E (L.op f x) (L.op g x) (L.op g y)
    ((L.right V.src).map line a) ((L.left U.tgt).map line k)
    (L.diag a k) (.extLam triangle (L.eval₂ a k sndP fstP)) := by
  let w := V.src.regular.ctx.wf
  refine triangleIntro ((L.right V.src).edge U) ((L.left U.tgt).edge V) (L.edge U V)
    (L.value U V (.snd (.var 0)) (.fst (.var 0))) ?_ ?_ ?_
  · let t := (U.enter diagonal).eval (.fst (.var 0))
    exact (L.congr diagonal (.refl t) ((V.enter diagonal).compare (.snd (.var 0)) (.fst (.var 0))
      (genericMember w diagonal))).trans (L.diagAt U V (.fst (.var 0))).sym
  · let t := (U.enter east).finish (.fst (.var 0)) (genericMember w east)
    exact (L.congr east t (.refl ((V.enter east).eval (.snd (.var 0))))).trans
      ((L.left U.tgt).atEdge V (.snd (.var 0))).sym
  · let t := (U.enter south).eval (.fst (.var 0))
    exact (L.congr south (.refl t) ((V.enter south).start (.snd (.var 0)) (genericMember w south))).trans
      ((L.right V.src).atEdge U (.fst (.var 0))).sym

def compare (C : HasType B Γ c (isSegal E)) :
    Path B Γ (hom E (L.op f x) (L.op g y))
      (comp c (L.op f x) (L.op f y) (L.op g y) ((L.left U.src).map line k) ((L.right V.tgt).map line a))
      (comp c (L.op f x) (L.op g x) (L.op g y) ((L.right V.src).map line a) ((L.left U.tgt).map line k)) :=
  ((L.lower U V).comparison C).concat ((L.upper U V).comparison C).reverse

end Pairing

def theorem66 (U : Edge B Γ (A.arrow D) f g a) (V : Edge B Γ A x y k)
    (C : HasType B Γ c (isSegal D)) :
    Path B Γ (hom D (f.app x) (g.app y))
      (comp c (f.app x) (f.app y) (g.app y) (.postDiagram line f k) (component a y))
      (comp c (f.app x) (g.app x) (g.app y) (component a x) (.postDiagram line g k)) :=
  (Pairing.application B Γ A D).compare U V C

end RSTT.Simplicial.Segal
