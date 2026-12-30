import Foundation.RSTT.Simplicial.Segal.Split.Horn

/-!
# Pasting the six values and evaluating on the section

The calculation uses the two outer beta steps of the tree and product
beta-eta, with all shape premises checked in the local face context.
-/
namespace RSTT.Simplicial.Segal.Split

variable {decls : List (Arity sig)}
open RSTT RSTT.Ordinary RSTT.Simplicial
open RSTT.Simplicial.PrismRetract (triple)

variable {n m : Nat} {Ξ : CubeCtx sig n} {Φ Ψ Ω : TopeCtx sig n}
  {Γ : Ctx sig n m} {A : Ty sig n m} {a b f : Tm sig n m}
  {p q x y z s t u v w : Point sig n}

variable {k : Side} {B : Base (Language.mk theory decls) n} {g h : Tm sig n m}
  {I : Cube sig} {φ ψ : Shape I} {b₀ : Tm sig (n+1) m}

abbrev prismCube := Cube.prod (power 3) (power 2)
def tree (k : Side) (q : Point sig n) : Tree n :=
  six k q.fst.fst.fst q.fst.fst.snd q.fst.snd q.snd.fst q.snd.snd

def paste (k : Side) (f : Tm sig n m) (q : Point sig n) := (tree k q).run f
def hat (k : Side) (f : Tm sig n m) := paste k (f.ps .weaken) (.var 0)
def sectionMap (k : Side) (f : Tm sig n m) := Tm.extLam box (hat k f)

def diag (k : Side) (p : Point sig n) : Point sig n :=
  match k with
  | .omit1 => .pair p p.fst
  | .omit2 => .pair p (.pair p.fst.snd p.snd)

def pull (k : Side) (f : Tm sig n m) :=
  Tm.extLam (simplex 3) (.eval (f.ps .weaken) (diag k (.var 0)))

def smallFill (k : Side) (A : Ty sig n m) (h : Tm sig n m) :=
  Ty.ext k.rim (simplex 3) (A.ps .weaken) h.openSection

def bigFill (k : Side) (A : Ty sig n m) (h : Tm sig n m) :=
  Ty.ext k.domain box (A.ps .weaken) (hat k h)

theorem fit (k : Side) (hq : Typed Ξ q prismCube) : Fits Ξ (tree k q) :=
  fits k hq.fst.fst.fst hq.fst.fst.snd hq.fst.snd hq.snd.fst hq.snd.snd

def result (d : D Ξ Φ (box.atPoint q)) (j : Faces Ξ Φ Ψ) (e : Reach Ξ Ψ (tree k q) p) :
    Output Ξ Ψ q.fst.fst.fst q.fst.fst.snd q.fst.snd q.snd.fst q.snd.snd k p := by
  rw [box, ProductOrder.productAt] at d
  exact output (d.left.left.bind j.useAt) (d.left.right.bind j.useAt) e

def inBox (d : D Ξ Φ (box.atPoint q)) (j : Faces Ξ Φ Ψ) (e : Reach Ξ Ψ (tree k q) p) :
    D Ξ Ψ ((simplex 3).atPoint p) := by
  have a := result d j e
  rw [box, ProductOrder.productAt] at d
  exact a.land j.wf (d.left.left.bind j.useAt) (d.left.right.bind j.useAt)

def eval (u : HasType B Γ f (.ext φ ψ (A.ps .weaken) b₀)) (hp : Typed B.cube p I)
    (h : Holds B (ψ.atPoint p)) : HasType B Γ (.eval f p) A := by
  have a := u.openSection.atMember hp h
  simp only [Judgment.ps, Tm.openSection, Tm.ps, Tm.ps_comp, Ty.ps_comp,
    PSub.weaken_single, Ty.ps_id, Tm.ps_id] at a
  exact a

def compare (u : HasType B Γ f (.ext φ ψ (A.ps .weaken) b₀)) (hp : Typed B.cube p I)
    (hq : Typed B.cube q I) (l : Holds B (ψ.atPoint p)) (r : Holds B (ψ.atPoint q))
    (e : D B.cube B.faces (.eq p q)) : TmEq B Γ (.eval f p) (.eval f q) A := by
  have a := u.evalPointEq hp hq l r ⟨l.context, e⟩
  rw [Ty.ps_comp, PSub.weaken_single, Ty.ps_id] at a
  exact a

variable {L K : Shape (power 3)}

def realize (c : IsType B Γ A)
    (u : HasType B Γ f (.ext L K (A.ps .weaken) b₀)) (hq : Typed B.cube q prismCube)
    (d : D B.cube B.faces (box.atPoint q))
    (land : ∀ {Ψ p}, Faces B.cube B.faces Ψ → Reach B.cube Ψ (tree k q) p →
      D B.cube Ψ (K.atPoint p)) : Pasted (decls := decls) B.cube B.faces Γ f A (tree k q) :=
  pasting _ (fit k hq) c
    (fun j e => eval (j.map u) (result d j e).typed ⟨j.wf, land j e⟩)
    (fun j e a => compare (j.map u) (result d j e).typed (result d j a).typed
      ⟨j.wf, land j e⟩ ⟨j.wf, land j a⟩ ((result d j e).agree (result d j a)))

def inside (c : IsType B Γ A)
    (u : HasType B Γ f (smallFill k A h)) (hq : Typed B.cube q prismCube)
    (d : D B.cube B.faces (box.atPoint q)) : Pasted (decls := decls) B.cube B.faces Γ f A (tree k q) :=
  realize c u hq d (fun j e => inBox d j e)

def outside (c : IsType B Γ A)
    (u : HasType B Γ h (.diagram k.rim A)) (hq : Typed B.cube q prismCube)
    (e : D B.cube B.faces (k.domain.atPoint q)) : Pasted (decls := decls) B.cube B.faces Γ h A (tree k q) :=
  let d := k.inc.apply hq e
  realize c u hq d (fun j a => rim hq (result d j a) (inBox d j a) (e.bind j.useAt))

theorem diagTyped (k : Side) (hp : Typed Ξ p (power 3)) : Typed Ξ (diag k p) prismCube := by
  cases k
  · exact .pair hp hp.fst
  · exact .pair hp (.pair hp.fst.snd hp.snd)

def diagMember (k : Side) (hp : Typed B.cube p (power 3)) (a : Holds B ((simplex 3).atPoint p)) :
    Holds B (box.atPoint (diag k p)) := by
  cases k
  · exact ProductOrder.direct.member hp hp.fst a ⟨a.context, a.proof.right⟩
  · let r : D B.cube B.faces (le p.snd p.fst.snd) := a.proof.left
    let e := Deriv.relCongr (S := sig) () (.symm (.betaSnd hp.fst.snd hp.snd))
      (.symm (.betaFst hp.fst.snd hp.snd)) r
    exact ProductOrder.direct.member hp (.pair hp.fst.snd hp.snd) a ⟨a.context, e⟩

def diagRim (hp : Typed B.cube p (power 3)) (a : Holds B (k.rim.atPoint p)) :
    Holds B (k.domain.atPoint (diag k p)) := by
  let d := diagMember k hp (B := B) ⟨a.context, (hornInSimplex 3 k.index).apply hp a.proof⟩
  let e := (ProductOrder.direct.projections (ψ := simplex 3) (ζ := simplex 2) d).2
  let v := diagTyped k hp
  have h : D B.cube B.faces (.eq p (diag k p).fst) := by
    cases k
    · exact .symm (.betaFst hp hp.fst)
    · exact .symm (.betaFst hp (.pair hp.fst.snd hp.snd))
  refine ⟨a.context, (Shape.Inclusion.unionLeft (k.rim.product (simplex 2))
    ((simplex 3).product horn₂₁) (T := theory)).apply v ?_⟩
  rw [ProductOrder.productAt]
  exact .conj (k.rim.transport hp h a.proof) e.proof

/-- Select the unmodified leaf on the diagonal even at a tie. -/
def fixed (k : Side) (hp : Typed Ξ p (power 3)) :
    Σ q, Reach Ξ Φ (tree k (diag k p)) q × D Ξ Φ (.eq q p) := by
  cases k
  · let e : D Ξ Φ (.eq (diag .omit1 p).fst p) := .betaFst hp hp.fst
    let u := (diagTyped .omit1 hp).fst
    let i := Deriv.fstCongr u e
    let j : D Ξ Φ (.eq (diag .omit1 p).snd p.fst) := .betaSnd hp hp.fst
    let a := Deriv.fstCongr (diagTyped .omit1 hp).snd j
    let b := Deriv.sndCongr (diagTyped .omit1 hp).snd j
    refine ⟨_, .left (.relCongr (S := sig) () a.symm (.symm (.fstCongr u.fst i))
      (leRefl hp.fst.fst)) (.left (.relCongr (S := sig) () (.symm (.sndCongr u.fst i))
      b.symm (leRefl hp.fst.snd)) .leaf), ?_⟩
    exact .trans (.pairCongr (.pair u.fst.fst u.fst.snd) u.snd (.symm (.eta u.fst))
      (.refl u.snd)) (.trans (.symm (.eta u)) e)
  · let v := Typed.pair hp.fst.snd hp.snd
    let e : D Ξ Φ (.eq (diag .omit2 p).fst p) := .betaFst hp v
    let u := (diagTyped .omit2 hp).fst
    let i := Deriv.fstCongr u e
    let j : D Ξ Φ (.eq (diag .omit2 p).snd (Point.pair p.fst.snd p.snd)) := .betaSnd hp v
    let a := (Deriv.fstCongr (diagTyped .omit2 hp).snd j).trans (.betaFst hp.fst.snd hp.snd)
    let b := (Deriv.sndCongr (diagTyped .omit2 hp).snd j).trans (.betaSnd hp.fst.snd hp.snd)
    refine ⟨_, .left (.relCongr (S := sig) () (.symm (.sndCongr u e)) b.symm
      (leRefl hp.snd)) (.left (.relCongr (S := sig) () a.symm (.symm (.sndCongr u.fst i))
      (leRefl hp.fst.snd)) .leaf), ?_⟩
    exact .trans (.pairCongr (.pair u.fst.fst u.fst.snd) u.snd (.symm (.eta u.fst))
      (.refl u.snd)) (.trans (.symm (.eta u)) e)

def diagonal (u : HasType B Γ f (.ext L K (A.ps .weaken) b₀)) (hp : Typed B.cube p (power 3))
    (a : Holds B (K.atPoint p)) (d : Pasted (decls := decls) B.cube B.faces Γ f A (tree k (diag k p))) :
    TmEq B Γ (paste k f (diag k p)) (.eval f p) A :=
  let v := fixed (Φ := B.faces) k hp
  let e := v.2.2.symm
  let h := e.rightTyped hp
  .trans (d.compute (.id a.context) v.2.1)
    (compare u h hp ⟨a.context, K.transport hp e a.proof⟩ a v.2.2)

end RSTT.Simplicial.Segal.Split
