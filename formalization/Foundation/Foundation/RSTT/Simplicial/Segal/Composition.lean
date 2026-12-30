import Foundation.RSTT.Simplicial.Segal.Pasting

/-!
# Triangles, composable pairs and the Segal condition (RS 5.2–5.4)

The Segal condition is an ordinary dependent product over all five
arguments. The type A can depend on any point or ordinary variable.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {x y z f g h k : Tm sig n m} {σ : TSub sig n m l}
  {s t : Point sig n}

def hom₂ (A : Ty sig n m) (f g h : Tm sig n m) : Ty sig n m :=
  .ext rim triangle (A.ps .weaken) (frame f g h)

def triangles (A : Ty sig n m) (f g : Tm sig n m) : Ty sig n (m+1) :=
  hom₂ (A.sub TSub.shift) (f.sub TSub.shift) (g.sub TSub.shift) (.var 0)

def composites (A : Ty sig n m) (x z f g : Tm sig n m) : Ty sig n m :=
  .sigma (hom A x z) (triangles A f g)

theorem elbow_sub (f g : Tm sig n m) (σ : TSub sig n m l) :
    (elbow f g).sub (TSub.ps .weaken σ) = elbow (f.sub σ) (g.sub σ) := by
  simp only [elbow, paste, Tm.sub, Tm.mixed]

theorem hom₂_sub (A : Ty sig n m) (f g h : Tm sig n m) (σ : TSub sig n m l) :
    (hom₂ A f g h).sub σ = hom₂ (A.sub σ) (f.sub σ) (g.sub σ) (h.sub σ) := by
  simp only [hom₂, frame, paste, Ty.sub, Tm.sub, elbow_sub, Ty.mixed, Tm.mixed]

theorem triangles_sub (A : Ty sig n m) (f g : Tm sig n m) (σ : TSub sig n m l) :
    (triangles A f g).sub (TSub.lift σ) = triangles (A.sub σ) (f.sub σ) (g.sub σ) := by
  rw [triangles, hom₂_sub, Ty.shift_sub, Tm.shift_sub, Tm.shift_sub]
  rfl

theorem triangles_inst (A : Ty sig n m) (f g h : Tm sig n m) :
    (triangles A f g).sub (TSub.one h) = hom₂ A f g h := by
  rw [triangles, hom₂_sub, Ty.drop_inst, Tm.drop_inst, Tm.drop_inst]
  rfl

theorem composites_sub (A : Ty sig n m) (x z f g : Tm sig n m) (σ : TSub sig n m l) :
    (composites A x z f g).sub σ =
      composites (A.sub σ) (x.sub σ) (z.sub σ) (f.sub σ) (g.sub σ) := by
  rw [composites, Ty.sub, hom_sub, triangles_sub]
  rfl

def triangleData (u : Edge B Γ A x y f) (v : Edge B Γ A y z g) (r : Edge B Γ A x z h) :
    ExtensionData B Γ rim triangle (A.ps .weaken) (frame f g h) :=
  let w := u.src.regular.ctx
  ⟨rimIn, w, u.src.regular.out.rebase (.enter w.wf triangle), (boundary u v r).typed⟩

def triangleFamily (u : Edge B Γ A x y f) (v : Edge B Γ A y z g) :
    IsType B (Γ.snoc (hom A x z)) (triangles A f g) := by
  let t := homForm u.src v.tgt
  have r := t.newest
  rw [hom_sub] at r
  exact (triangleData (u.wk t) (v.wk t) ⟨u.src.wk t, v.tgt.wk t, r⟩).form

def compositeForm (u : Edge B Γ A x y f) (v : Edge B Γ A y z g) :
    IsType B Γ (composites A x z f g) :=
  .sigmaF (homForm u.src v.tgt) (triangleFamily u v)

def pair (u : Edge B Γ A x y f) (v : Edge B Γ A y z g) (r : Edge B Γ A x z h)
    (p : HasType B Γ k (hom₂ A f g h)) : HasType B Γ (.pair h k) (composites A x z f g) :=
  .pair (homForm u.src v.tgt) (triangleFamily u v) r.arrow (by rw [triangles_inst]; exact p)

def witness (p : HasType B Γ k (composites A x z f g)) :
    HasType B Γ k.snd (hom₂ A f g k.fst) := by
  have t := Derivation.snd p
  rw [triangles_inst] at t
  exact t

/-- The arrow selected by the center of (5.4). -/
def composite (c : Contr B Γ (composites A x z f g)) :
    HasType B Γ c.term.fst.fst (hom A x z) := .fst c.center

def compWitness (c : Contr B Γ (composites A x z f g)) :
    HasType B Γ c.term.fst.snd (hom₂ A f g c.term.fst.fst) := witness c.center

def unique (u : Edge B Γ A x y f) (v : Edge B Γ A y z g) (r : Edge B Γ A x z h)
    (p : HasType B Γ k (hom₂ A f g h)) (c : Contr B Γ (composites A x z f g)) :
    Path B Γ (hom A x z) c.term.fst.fst h := by
  let t := compositeForm u v
  let X := homForm u.src v.tgt
  have a := t.newest
  rw [composites_sub] at a
  have fst : HasType B (Γ.snoc (composites A x z f g)) (.fst (.var 0))
      ((hom A x z).sub TSub.shift) := by rw [hom_sub]; exact .fst a
  let b := Segal.pair u v r p
  let d := (c.line b).ap (.lam t fst)
  have i := Derivation.piBeta t fst c.center
  have j := Derivation.piBeta t fst b
  rw [Ty.drop_inst] at i j
  exact d.changeEnds i (j.trans (.fstBeta X (triangleFamily u v) r.arrow
    (by rw [triangles_inst]; exact p)))

def atArrow (A : Ty sig n m) (x y z f : Tm sig n m) : Ty sig n m :=
  .pi (hom A y z) (composites (A.sub TSub.shift) (x.sub TSub.shift) (z.sub TSub.shift)
    (f.sub TSub.shift) (.var 0)).isContr

theorem atArrow_sub (A : Ty sig n m) (x y z f : Tm sig n m) (σ : TSub sig n m l) :
    (atArrow A x y z f).sub σ =
      atArrow (A.sub σ) (x.sub σ) (y.sub σ) (z.sub σ) (f.sub σ) := by
  simp only [atArrow, Ty.sub, hom_sub, Ty.isContr_sub, composites_sub, Ty.shift_sub, Tm.shift_sub]
  rfl

def atTarget (A : Ty sig n m) (x y z : Tm sig n m) : Ty sig n m :=
  .pi (hom A x y) (atArrow (A.sub TSub.shift) (x.sub TSub.shift) (y.sub TSub.shift)
    (z.sub TSub.shift) (.var 0))

theorem atTarget_sub (A : Ty sig n m) (x y z : Tm sig n m) (σ : TSub sig n m l) :
    (atTarget A x y z).sub σ =
      atTarget (A.sub σ) (x.sub σ) (y.sub σ) (z.sub σ) := by
  simp only [atTarget, Ty.sub, hom_sub, atArrow_sub, Ty.shift_sub, Tm.shift_sub]
  rfl

def atMiddle (A : Ty sig n m) (x y : Tm sig n m) : Ty sig n m :=
  .pi A (atTarget (A.sub TSub.shift) (x.sub TSub.shift) (y.sub TSub.shift) (.var 0))

theorem atMiddle_sub (A : Ty sig n m) (x y : Tm sig n m) (σ : TSub sig n m l) :
    (atMiddle A x y).sub σ =
      atMiddle (A.sub σ) (x.sub σ) (y.sub σ) := by
  simp only [atMiddle, Ty.sub, atTarget_sub, Ty.shift_sub, Tm.shift_sub]
  rfl

def atSource (A : Ty sig n m) (x : Tm sig n m) : Ty sig n m :=
  .pi A (atMiddle (A.sub TSub.shift) (x.sub TSub.shift) (.var 0))

theorem atSource_sub (A : Ty sig n m) (x : Tm sig n m) (σ : TSub sig n m l) :
    (atSource A x).sub σ =
      atSource (A.sub σ) (x.sub σ) := by
  simp only [atSource, Ty.sub, atMiddle_sub, Ty.shift_sub, Tm.shift_sub]
  rfl

def isSegal (A : Ty sig n m) : Ty sig n m :=
  .pi A (atSource (A.sub TSub.shift) (.var 0))

theorem isSegal_sub (A : Ty sig n m) (σ : TSub sig n m l) :
    (isSegal A).sub σ =
      isSegal (A.sub σ) := by
  simp only [isSegal, Ty.sub, atSource_sub, Ty.shift_sub]
  rfl

def segalForm (t : IsType B Γ A) : IsType B Γ (isSegal A) := by
  let a := t.wk t
  let b := a.wk a
  let X := (t.newest.wk a).wk b
  let Y := a.newest.wk b
  let Z := b.newest
  let d := homForm X Y
  let e := homForm (Y.wk d) (Z.wk d)
  have r := d.newest
  have s := e.newest
  rw [hom_sub] at r s
  let u := Edge.mk (X.wk d) (Y.wk d) r
  let v := Edge.mk ((Y.wk d).wk e) ((Z.wk d).wk e) s
  exact .piF t (.piF a (.piF b (.piF d (.piF e (compositeForm (u.wk e) v).isContr))))

def specialize (c : Witness B Γ (isSegal A)) (u : Edge B Γ A x y f)
    (v : Edge B Γ A y z g) : Contr B Γ (composites A x z f g) := by
  have a := Derivation.app c.typed u.src
  rw [atSource_sub, Ty.drop_inst] at a
  have b := Derivation.app a u.tgt
  rw [atMiddle_sub, Ty.drop_inst, Tm.drop_inst] at b
  have i := Derivation.app b v.tgt
  rw [atTarget_sub, Ty.drop_inst, Tm.drop_inst, Tm.drop_inst] at i
  have j := Derivation.app i u.arrow
  rw [atArrow_sub, Ty.drop_inst, Tm.drop_inst, Tm.drop_inst, Tm.drop_inst] at j
  have r := Derivation.app j v.arrow
  rw [Ty.isContr_sub, composites_sub, Ty.drop_inst, Tm.drop_inst, Tm.drop_inst, Tm.drop_inst] at r
  exact r.witness

/-- Introduce the five Π binders from a construction valid after base
change by ordinary substitutions. -/
def introduce (t : IsType B Γ A)
    (make : ∀ {l} {Δ : Ctx sig n l} {σ : TSub sig n m l} {x y z f g},
      TypedSubst B Γ Δ σ → Edge B Δ (A.sub σ) x y f → Edge B Δ (A.sub σ) y z g →
      Contr B Δ (composites (A.sub σ) x z f g)) :
    Witness B Γ (isSegal A) := by
  let a := t.wk t
  let b := a.wk a
  let X := (t.newest.wk a).wk b
  let Y := a.newest.wk b
  let Z := b.newest
  let d := homForm X Y
  let e := homForm (Y.wk d) (Z.wk d)
  have r := d.newest
  have s := e.newest
  rw [hom_sub] at r s
  let u := (Edge.mk (X.wk d) (Y.wk d) r).wk e
  let v := Edge.mk ((Y.wk d).wk e) ((Z.wk d).wk e) s
  let ρ := ((((TypedSubst.shift t.extend).comp (.shift a.extend)).comp
    (.shift b.extend)).comp (.shift d.extend)).comp (.shift e.extend)
  simp only [Ty.sub_comp] at u v ρ
  have q := make ρ u v
  refine Witness.lam (Witness.lam (Witness.lam (Witness.lam (Witness.lam ?_))))
  simp only [Ty.sub_comp]
  exact q

end RSTT.Simplicial.Segal
