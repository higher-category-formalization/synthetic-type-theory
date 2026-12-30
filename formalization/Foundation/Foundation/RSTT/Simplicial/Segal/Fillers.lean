import Foundation.RSTT.Simplicial.Segal.Faces

/-!
# From composable edges to a strict horn filler (RS 5.5)

Compute 4.4 and 4.5 directly on the common presentation of the rim.
The two directions keep the triangle, changing its boundary data.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {x y z f g h k : Tm sig n m} {σ : TSub sig n m l}
  {s t : Point sig n}

variable (u : Edge B Γ A x y f) (v : Edge B Γ A y z g)

def unpack (d : Tm sig n m) : Tm sig n m :=
  .pair (diagonalEdge d) (.extLam triangle d.openSection)

def pack (p : Tm sig n m) : Tm sig n m := .extLam triangle p.snd.openSection

theorem unpack_sub (d : Tm sig n m) (σ : TSub sig n m l) :
    (unpack d).sub σ = unpack (d.sub σ) := by
  simp only [unpack, Tm.sub, diagonalEdge_sub, Tm.openSection_sub]

theorem pack_sub (d : Tm sig n m) (σ : TSub sig n m l) :
    (pack d).sub σ = pack (d.sub σ) := by
  simp only [pack, Tm.sub, Tm.openSection_sub]

include u v

/-- On the diagonal, (s,s) is equal to the generic pair (s,t).
Use local comparison at this face, including the η equality of pairs. -/
def onDiagonal (d : HasType B Γ k (filler A f g)) :
    TmEq (B.over diagonal) (Γ.ps .weaken) k.openSection (atP (diagonalEdge k) fstP)
      (A.ps .weaken) := by
  let w := u.src.regular.ctx.wf
  let e := (homData u.src v.tgt).openIntro (diagonalBody d) (diagonalBoundary u v d)
  let i := genericMember (B := B) w diagonal
  let p : Typed (B.over diagonal).cube (.var 0) (power 2) := .var 0
  have a := faceEq (K := diagonal) w e p.fst ⟨i.context, .truth⟩
  rw [open_change, atP, Tm.ps, Tm.ps_comp, weak_change] at a
  let t := includeMember diagInTriangle p i
  let q := Typed.pair p.fst p.fst
  let j : Holds (B.over diagonal) (diagonal.atPoint (.pair fstP fstP)) :=
    ⟨i.context, .trans (.betaSnd p.fst p.fst) (.symm (.betaFst p.fst p.fst))⟩
  let l := compareFace d p q t (includeMember diagInTriangle q j)
    ⟨i.context, .trans (.eta p) (.pairCongr p.fst p.snd (.refl p.fst) i.proof)⟩
  exact l.trans a.sym

def completeBoundary (d : HasType B Γ k (filler A f g)) :
    TmEq (B.over rim) (Γ.ps .weaken) k.openSection (frame f g (diagonalEdge k))
      (A.ps .weaken) :=
  let w := u.src.regular.ctx.wf
  (boundary u v (diagonalTyped u v d)).unique (d.openSection.restrict w rimIn)
    (onDiagonal u v d) (d.openBoundary w)

def unpackTyped (d : HasType B Γ k (filler A f g)) :
    HasType B Γ (unpack k) (composites A x z f g) :=
  let r := diagonalTyped u v d
  pair u v r ((triangleData u v r).intro d.openSection (completeBoundary u v d))

def forgetBoundary (p : HasType B Γ k (composites A x z f g)) :
    TmEq (B.over horn₂₁) (Γ.ps .weaken) k.snd.openSection (elbow f g) (A.ps .weaken) :=
  let w := u.src.regular.ctx.wf
  let r := Edge.mk u.src v.tgt (Derivation.fst p)
  (((witness p).openBoundary w).restrict w (.unionRight diagonal horn₂₁)).trans
    (boundary u v r).second

def packTyped (p : HasType B Γ k (composites A x z f g)) :
    HasType B Γ (pack k) (filler A f g) :=
  (fillerData u v).intro (witness p).openSection (forgetBoundary u v p)

def packUnpack (d : HasType B Γ k (filler A f g)) :
    TmEq B Γ (pack (unpack k)) k (filler A f g) := by
  let r := diagonalTyped u v d
  let t := triangleData u v r
  let e := t.openIntro d.openSection (completeBoundary u v d)
  have a := Derivation.sndBetaOf (triangleFamily u v) r.arrow
    (b := .extLam triangle k.openSection)
    (by rw [triangles_inst]; exact t.intro d.openSection (completeBoundary u v d))
  rw [triangles_inst] at a
  let b := (fillerData u v).congr (a.openEq.trans e)
    (forgetBoundary u v (unpackTyped u v d))
  exact b.trans (.sym (.extEta d))

/-- Reading the diagonal after forgetting it recovers the first field. -/
def diagonalPack (p : HasType B Γ k (composites A x z f g)) :
    TmEq B Γ k.fst (diagonalEdge (pack k)) (hom A x z) := by
  let w := u.src.regular.ctx.wf
  let r := Edge.mk u.src v.tgt (Derivation.fst p)
  let t := (fillerData u v).openIntro (witness p).openSection (forgetBoundary u v p)
  let e := ((witness p).openBoundary w).restrict w (.unionLeft diagonal horn₂₁)
  let h := (t.restrict w diagInTriangle).trans (e.trans (boundary u v r).first)
  have q := faceEq w h (.pair (.var 0) (.var 0)) (diagMember w line)
  rw [open_change] at q
  simp only [Tm.ps, Tm.ps_comp, weak_change] at q
  let i : Typed (B.over line).cube (.var 0) interval := .var 0
  let l := (r.enter line).compare (.fst (.pair i i)) i
    ⟨(BaseMap.enter w line).wf, .betaFst i i⟩
  exact (Derivation.extEta r.arrow).trans ((homData u.src v.tgt).congr
    (q.trans l).sym (r.arrow.openBoundary w))

def unpackPack (p : HasType B Γ k (composites A x z f g)) :
    TmEq B Γ (unpack (pack k)) k (composites A x z f g) := by
  let w := u.src.regular.ctx.wf
  let r := Edge.mk u.src v.tgt (Derivation.fst p)
  let a := witness p
  let t := (fillerData u v).openIntro a.openSection (forgetBoundary u v p)
  have e := (Derivation.extEta a).trans
    ((triangleData u v r).congr t.sym (a.openBoundary w))
  change TmEq _ _ _ _ (hom₂ A f g k.fst) at e
  rw [← triangles_inst] at e
  exact .sym (.trans (.sigmaEta p) ((triangleFamily u v).pairCongr (diagonalPack u v p) e))

def fillerIso :
    JudgmentalIso B Γ (filler A f g) (composites A x z f g)
      (.lam (unpack (.var 0))) (.lam (pack (.var 0))) := by
  let L := (fillerData u v).form
  let R := compositeForm u v
  have d : HasType B (Γ.snoc (filler A f g)) (.var 0) ((filler A f g).sub TSub.shift) := L.newest
  have p := R.newest
  rw [filler_sub] at d
  rw [composites_sub] at p
  refine .ofBodies ?_ ?_ ?_ ?_
  · rw [composites_sub]
    exact unpackTyped (u.wk L) (v.wk L) d
  · rw [filler_sub]
    exact packTyped (u.wk R) (v.wk R) p
  · rw [pack_sub, filler_sub]
    exact packUnpack (u.wk L) (v.wk L) d
  · rw [unpack_sub, composites_sub]
    exact unpackPack (u.wk R) (v.wk R) p

end RSTT.Simplicial.Segal
