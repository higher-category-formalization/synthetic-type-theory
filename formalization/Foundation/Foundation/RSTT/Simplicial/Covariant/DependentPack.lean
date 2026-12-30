import Foundation.RSTT.Simplicial.Covariant.DependentCells

/-!
# The strict filler and the pair of RS (8.12)

The maps reuse the raw terms of RS 5.5. Their dependent typing uses
the actual base triangle on the two-dimensional faces. At the diagonal,
comparison of the two point arguments uses the local equality of the
coordinates, via evalPointEq.
-/
namespace RSTT.Simplicial.Segal.DependentTriangle

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {P : Ty sig n (m+1)} {x y u v f g : Tm sig n m}
  {a b q : Tm sig (n+1) m} {σ : TSub sig n m l}
  {s t : Point sig n}

variable {w z h k i j d : Tm sig n m} {I J : Cube sig} {U : Shape I} {V : Shape J}
  {p : Point sig (n+1)}

def compareAt {D : Shape J} {t : Point sig (n+1)}
    (r : HasType B Γ d (.ext D V (through P f.openSection) b))
    (hp : Typed (B.over U).cube p J) (ht : Typed (B.over U).cube t J)
    (u : Holds (B.over U) (V.atPoint p)) (v : Holds (B.over U) (V.atPoint t))
    (e : Holds (B.over U) (.eq p t)) :
    TmEq (B.over U) (Γ.ps .weaken) (atP d p) (atP d t) (through P (atP f p)) := by
  have a := r.rebase (.enter r.regular.ctx.wf U)
  rw [Judgment.ps, Ty.ps] at a
  have t := a.evalPointEq hp ht u v e
  have law : PSub.comp (PSub.lift PSub.weaken) (.single p) = changePoint p := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [Ty.ps_comp, law, through, Ty.mixed, TSub.ps_one, Ty.ps_comp, weak_change, open_change] at t
  exact t

namespace Span

variable (S : Span B Γ A P x y z f g h k u v w i j)
include S

def diagBeta (r : HasType B Γ d (sections P k i j)) :
    TmEq (B.over line) (Γ.ps .weaken) (diagonalEdge d).openSection (atP d diagP)
      (through P h.openSection) :=
  let t := edgeAlong S.family S.cell.diag S.src
  let b := S.tgt
  let y := S.diagonalBody r
  let e := S.low r
  let a := S.high r
  let q := t.start.ctx.wf
  (t.both b).openIntro y (.localEq (genericMember q boundary₁)
    (y.restrict q ⟨.truth⟩) (t.both b).boundary
    (overBranch boundary₁ q (e.trans (t.firstEq b).sym))
    (overBranch boundary₁ q (a.trans (t.lastEq b).sym)))

def onDiagonal (r : HasType B Γ d (sections P k i j)) :
    TmEq (B.over Simplicial.diagonal) (Γ.ps .weaken)
      d.openSection (atP (diagonalEdge d) fstP) (through P k.openSection) := by
  let z := S.src.regular.ctx.wf
  let e := genericMember (B := B) z Simplicial.diagonal
  let a : Typed (B.over Simplicial.diagonal).cube (.var 0) (power 2) := .var 0
  have h := face (U := Simplicial.diagonal) z (S.diagBeta r) a.fst ⟨e.context,.truth⟩
  rw [open_change, atP, Tm.ps, Tm.ps_comp, weak_change] at h
  let p := Typed.pair a.fst a.fst
  let m : Holds (B.over Simplicial.diagonal) (Simplicial.diagonal.atPoint (.pair fstP fstP)) :=
    ⟨e.context,.trans (.betaSnd a.fst a.fst) (.symm (.betaFst a.fst a.fst))⟩
  let b := compareAt r a p (includeMember diagInTriangle a e) (includeMember diagInTriangle p m)
    ⟨e.context,.trans (.eta a) (.pairCongr a.fst a.snd (.refl a.fst) e.proof)⟩
  exact b.trans (.eqConv h.sym (.tySym S.onDiag))

def complete (r : HasType B Γ d (sections P k i j)) :
    TmEq (B.over rim) (Γ.ps .weaken) d.openSection (frame i j (diagonalEdge d))
      (through P k.openSection) :=
  let z := S.src.regular.ctx.wf
  let a := S.diagonal r
  .localEq (genericMember z rim) (r.openSection.restrict z rimIn) (S.rimData a).boundary
    (overBranch rim z ((S.onDiagonal r).trans (S.rimDiag a).sym))
    (overBranch rim z ((r.openBoundary z).trans (S.rimHorn a).sym))

def unpackTyped (r : HasType B Γ d (sections P k i j)) :
    HasType B Γ (unpack d) (pairs P h k u w i j) :=
  .pair S.arrows S.familyOfCells (S.diagonal r)
    (by rw [cells_inst]; exact (S.rimData (S.diagonal r)).intro r.openSection (S.complete r))

def forget (r : HasType B Γ d (pairs P h k u w i j)) :
    TmEq (B.over horn₂₁) (Γ.ps .weaken) d.snd.openSection (elbow i j) (through P k.openSection) :=
  let z := S.src.regular.ctx.wf
  (((secondCell r).openBoundary z).restrict z (.unionRight Simplicial.diagonal horn₂₁)).trans
    (S.rimHorn (.fst r))

def packTyped (r : HasType B Γ d (pairs P h k u w i j)) :
    HasType B Γ (pack d) (sections P k i j) :=
  S.data.intro (secondCell r).openSection (S.forget r)

def diagonalPack (r : HasType B Γ d (pairs P h k u w i j)) :
    TmEq B Γ d.fst (diagonalEdge (pack d)) (overHom (through P h.openSection) u w) := by
  let z := S.src.regular.ctx.wf
  let a := Derivation.fst r
  let t := S.data.openIntro (secondCell r).openSection (S.forget r)
  let e := ((secondCell r).openBoundary z).restrict z (.unionLeft Simplicial.diagonal horn₂₁)
  let y := (t.restrict z diagInTriangle).trans (e.trans (S.rimDiag a))
  have q := face z y (.pair (.var 0) (.var 0)) (diagMember z line)
  rw [open_change] at q
  simp only [atP, Tm.ps, Tm.ps_comp, weak_change] at q
  let b : Typed (B.over line).cube (.var 0) interval := .var 0
  let i := (BaseMap.enter (B := B) z line).wf
  let k := compareAt a b (.fst (.pair b b)) ⟨i,.truth⟩ ⟨i,.truth⟩ ⟨i,.symm (.betaFst b b)⟩
  exact (Derivation.extEta a).trans (a.regular.out.openExt.congr
    (k.trans (.eqConv q.sym S.diagFiber)) (a.openBoundary z))

def unpackPack (r : HasType B Γ d (pairs P h k u w i j)) :
    TmEq B Γ (unpack (pack d)) d (pairs P h k u w i j) := by
  let z := S.src.regular.ctx.wf
  let a := secondCell r
  let t := S.data.openIntro a.openSection (S.forget r)
  have e := (Derivation.extEta a).trans ((S.rimData (.fst r)).congr t.sym (a.openBoundary z))
  change TmEq _ _ _ _ (cellTy P k i j d.fst) at e
  rw [← cells_inst] at e
  exact .sym (.trans (.sigmaEta r) (S.familyOfCells.pairCongr (S.diagonalPack r) e))

def retract :
    JudgmentalRetract B Γ (pairs P h k u w i j) (sections P k i j)
      (.lam (pack (.var 0))) (.lam (unpack (.var 0))) := by
  let L := S.form
  let R : IsType B Γ (sections P k i j) := S.data.form
  have l := L.newest
  have r := R.newest
  rw [pairs_sub] at l
  rw [sections_sub] at r
  refine .ofBodies ?_ ?_ ?_
  · rw [sections_sub]; exact (S.wk L).packTyped l
  · rw [pairs_sub]; exact (S.wk R).unpackTyped r
  · rw [unpack_sub, pairs_sub]; exact (S.wk L).unpackPack l

/-- RS (8.12), including both the arrow and the triangle witness. -/
def pairContr (c : Covariant B Γ A P) (ax : Relative.Funext B Γ hi line) :
    Contr B Γ (pairs P h k u w i j) := S.retract.contract (S.contract c ax)

end Span
end RSTT.Simplicial.Segal.DependentTriangle
