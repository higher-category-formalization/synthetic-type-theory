import Foundation.RSTT.Simplicial.Segal.ReadFace

/-!
# The space of all choices of the missing triangular face

Keep the other three faces fixed. The two maps between the sum and
the strict horn filler reabstract along different boundary inclusions.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary
open PrismRetract (triple)

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A : Ty sig n m} {x y z w f g h a b c d u v i j k : Tm sig n m} {σ : TSub sig n m l}

namespace Shell

def family (A : Ty sig n m) (u v i : Tm sig n m) :=
  fill (A.sub TSub.shift) (u.sub TSub.shift) (v.sub TSub.shift) (i.sub TSub.shift) (.var 0)

def choices (A : Ty sig n m) (f b d u v i : Tm sig n m) :=
  Ty.sigma (hom₂ A f b d) (family A u v i)

theorem family_sub (A : Ty sig n m) (u v i : Tm sig n m) (σ : TSub sig n m l) :
    (family A u v i).sub σ.lift = family (A.sub σ) (u.sub σ) (v.sub σ) (i.sub σ) := by
  simp only [family, fill_sub, Ty.shift_sub, Tm.shift_sub]
  rfl

theorem family_inst (A : Ty sig n m) (u v i j : Tm sig n m) :
    (family A u v i).sub (TSub.one j) = fill A u v i j := by
  simp only [family, fill_sub, Ty.drop_inst, Tm.drop_inst]
  rfl

theorem choices_sub (A : Ty sig n m) (f b d u v i : Tm sig n m) (σ : TSub sig n m l) :
    (choices A f b d u v i).sub σ = choices (A.sub σ) (f.sub σ) (b.sub σ) (d.sub σ)
      (u.sub σ) (v.sub σ) (i.sub σ) := by rw [choices, Ty.sub, hom₂_sub, family_sub]; rfl

def extract (k : Tm sig n m) := Tm.pair (read k) (.extLam (simplex 3) k.openSection)
def forget (k : Tm sig n m) := Tm.extLam (simplex 3) k.snd.openSection

theorem extract_sub (k : Tm sig n m) (σ : TSub sig n m l) :
    (extract k).sub σ = extract (k.sub σ) := by
  simp only [extract, Tm.sub, read_sub, Tm.openSection_sub]

theorem forget_sub (k : Tm sig n m) (σ : TSub sig n m l) :
    (forget k).sub σ = forget (k.sub σ) := by
  simp only [forget, Tm.sub, Tm.openSection_sub]

def selected (p : HasType B Γ k (choices A f b d u v i)) :
    HasType B Γ k.snd (fill A u v i k.fst) := by
  have e := Derivation.snd p
  rw [family_inst] at e
  exact e

theorem atP_change (k : Tm sig n m) (p q : Point sig (n+1)) :
    (atP k p).ps (changePoint q) = atP k (p.subst (changePoint q)) := by
  rw [atP, Tm.ps, Tm.ps_comp, weak_change]

variable (D : Shell B Γ A x y z w f g h a b d u v i j)
include D

def replaceLower {j' : Tm sig n m} (e : HasType B Γ j' (hom₂ A f b d)) :
    Shell B Γ A x y z w f g h a b d u v i j' :=
  ⟨D.front, D.back, D.upper, D.lower.withTriangle e⟩

def familyForm : IsType B (Γ.snoc (hom₂ A f b d)) (family A u v i) := by
  let c := D.lower.triangle.regular.out
  have e := c.newest
  rw [hom₂_sub] at e
  exact ((D.sub (.shift c.extend)).replaceLower e).form

def choicesForm : IsType B Γ (choices A f b d u v i) :=
  .sigmaF D.lower.triangle.regular.out D.familyForm

def onMissing (e : HasType B Γ k (partialFill A u v i)) :
    TmEq (B.over (face 3 2)) (Γ.ps .weaken) k.openSection
      (atP (read k) (.pair s r)) (A.ps .weaken) := by
  let W := e.regular.ctx.wf
  let H := genericMember (B := B) W (face 3 2)
  let P : Typed (B.over (face 3 2)).cube (.var 0) (power 3) := .var 0
  let Q := Typed.pair P.fst.fst P.snd
  let Z := triangleMember (B := B.over (face 3 2)) H.context
    (leTrans H.proof.left.left H.proof.left.right)
  let a := (triangleData D.lower.base D.lower.side D.lower.diag).openIntro
    (readBody e) (D.readBoundary e)
  have v := faceEq W a Q Z
  rw [open_change, atP_change] at v
  let Y := includeMember (faceInSimplex 3 2) (dupTyped Q) (dupFace Q Z)
  have l : Holds (B.over (face 3 2)) (.eq (.var 0) (dup (.pair s r))) :=
    ⟨H.context, .trans (.eta P) (.pairCongr P.fst P.snd
      (.trans (.eta P.fst) (.pairCongr P.fst.fst P.fst.snd
        (.symm (.betaFst P.fst.fst P.snd)) (.trans H.proof.right.symm
          (.symm (.betaSnd P.fst.fst P.snd))))) (.symm (.betaSnd P.fst.fst P.snd)))⟩
  exact (compareFace e P (dupTyped Q) (includeMember (faceInSimplex 3 2) P H) Y l).trans v.sym

def prescribed (e : HasType B Γ k (partialFill A u v i)) :
    TmEq (B.over (Simplicial.boundary 3)) (Γ.ps .weaken) k.openSection
      (fourFaces u v i (read k)) (A.ps .weaken) :=
  let W := e.regular.ctx.wf
  let U := D.replaceLower (D.readCell e).triangle
  let v := e.openSection.restrict W (rimSame.forward.trans (boundaryInSimplex 3))
  (U.fullPatch.unique v (D.onMissing e) (e.openBoundary W)).restrict W rimSame.backward

def extractTyped (e : HasType B Γ k (partialFill A u v i)) :
    HasType B Γ (extract k) (choices A f b d u v i) := by
  let q := (D.readCell e).triangle
  exact .pair D.lower.triangle.regular.out D.familyForm q
    (by rw [family_inst]; exact (D.replaceLower q).data.intro e.openSection (D.prescribed e))

def onHorn (p : HasType B Γ k (choices A f b d u v i)) :
    TmEq (B.over horn32) (Γ.ps .weaken) k.snd.openSection (threeFaces u v i) (A.ps .weaken) :=
  let W := p.regular.ctx.wf
  let h := (Shape.Inclusion.unionRight (face 3 2) horn32 (T := theory)).trans rimSame.forward
  ((selected p).openBoundary W |>.restrict W h).trans (D.replaceLower (.fst p)).fullPatch.second

def forgetTyped (p : HasType B Γ k (choices A f b d u v i)) :
    HasType B Γ (forget k) (partialFill A u v i) :=
  D.partialData.intro (selected p).openSection (D.onHorn p)

def forgetExtract (e : HasType B Γ k (partialFill A u v i)) :
    TmEq B Γ (forget (extract k)) k (partialFill A u v i) := by
  let q := (D.readCell e).triangle
  let t := (D.replaceLower q).data
  let z := t.openIntro e.openSection (D.prescribed e)
  have a := Derivation.sndBetaOf D.familyForm q (b := .extLam (simplex 3) k.openSection)
    (by rw [family_inst]; exact t.intro e.openSection (D.prescribed e))
  rw [family_inst] at a
  let b := D.partialData.congr (a.openEq.trans z) (D.onHorn (D.extractTyped e))
  exact b.trans (.sym (.extEta e))

def recover (p : HasType B Γ k (choices A f b d u v i)) :
    TmEq B Γ k.fst (read (forget k)) (hom₂ A f b d) := by
  let W := p.regular.ctx.wf
  let r := D.replaceLower (Derivation.fst p)
  let t := D.partialData.openIntro (selected p).openSection (D.onHorn p)
  let h := (Shape.Inclusion.unionLeft (face 3 2) horn32 (T := theory)).trans rimSame.forward
  let v := ((selected p).openBoundary W).restrict W h
  let z := (t.restrict W (faceInSimplex 3 2)).trans (v.trans r.fullPatch.first)
  let a := genericMember (B := B) W triangle
  let P : Typed (B.over triangle).cube (.var 0) (power 2) := .var 0
  let l := dupCoords (B := B.over triangle) P
  have o := readValue W z (dupFace P a)
  rw [atP_change k.fst] at o
  let C := r.lower.enter triangle
  let Q := dupTyped P
  let e := Deriv.pairCongr Q.fst.fst Q.snd l.first l.third
  have j := C.triangle.evalPointEq (.pair Q.fst.fst Q.snd) P
    ⟨a.context, triangle.transport P (.trans (.eta P) e.symm) a.proof⟩ a
    ⟨a.context, .trans e (.symm (.eta P))⟩
  rw [Ty.ps_comp, PSub.weaken_single, Ty.ps_id] at j
  exact (Derivation.extEta r.lower.triangle).trans
    ((triangleData r.lower.base r.lower.side r.lower.diag).congr (o.trans j).sym
      (r.lower.triangle.openBoundary W))

def extractForget (p : HasType B Γ k (choices A f b d u v i)) :
    TmEq B Γ (extract (forget k)) k (choices A f b d u v i) := by
  let W := p.regular.ctx.wf
  let q := selected p
  let t := D.partialData.openIntro q.openSection (D.onHorn p)
  have e := (Derivation.extEta q).trans
    ((D.replaceLower (.fst p)).data.congr t.sym (q.openBoundary W))
  change TmEq _ _ _ _ (fill A u v i k.fst) at e
  rw [← family_inst] at e
  exact .sym (.trans (.sigmaEta p) (D.familyForm.pairCongr (D.recover p) e))

def fourthIso :
    JudgmentalIso B Γ (partialFill A u v i) (choices A f b d u v i)
      (.lam (extract (.var 0))) (.lam (forget (.var 0))) := by
  let L : IsType B Γ (partialFill A u v i) := D.partialData.form
  let R := D.choicesForm
  have p := L.newest
  have q := R.newest
  rw [partialFill_sub] at p
  rw [choices_sub] at q
  let l := D.sub (.shift L.extend)
  let r := D.sub (.shift R.extend)
  refine .ofBodies ?_ ?_ ?_ ?_
  · rw [choices_sub]; exact l.extractTyped p
  · rw [partialFill_sub]; exact r.forgetTyped q
  · rw [forget_sub, partialFill_sub]; exact l.forgetExtract p
  · rw [extract_sub, choices_sub]; exact r.extractForget q

end Shell
end RSTT.Simplicial.Segal
