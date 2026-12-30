import Foundation.RSTT.Ordinary.Derived.Identity.Internal

/-!
# RS 4.11. The converse to relative function extensionality

The three schemata below are local to a base, a pair of shapes and an
ordinary context. They can be used under additional ordinary binders.
Each invocation supplies a typed object term. In particular the two uses
of homotopy extension in the converse involve different families.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l : Nat}
  {B : Base T n} {Γ : Ctx S n m} {Θ : Ctx S n l} {I : Cube S} {φ ψ : Shape I}
  {X : Ty S (n+1) m} {a b e : Tm S (n+1) m} {f g p : Tm S n m}

namespace Relative

/-- The contexts available to a schema at Γ. Formation is supplied at use. -/
inductive Above (Γ : Ctx S n m) : {l : Nat} → Ctx S n l → Type where
  | here : Above Γ Γ
  | next {l : Nat} {Δ : Ctx S n l} {A : Ty S n l} : Above Γ Δ → Above Γ (Δ.snoc A)

structure Funext (B : Base T n) (Γ : Ctx S n m) {I : Cube S} (φ ψ : Shape I) where
  atFamily : ∀ {l} {Δ : Ctx S n l} {Y c}, Above Γ Δ → ExtensionData B Δ φ ψ Y c →
    Witness B Δ (.relativeFunext φ ψ Y c)

structure Consequences (B : Base T n) (Γ : Ctx S n m) {I : Cube S} (φ ψ : Shape I) where
  paths : ∀ {l} {Δ : Ctx S n l} {Y c u v}, Above Γ Δ →
    HasType B Δ u (.ext φ ψ Y c) → HasType B Δ v (.ext φ ψ Y c) →
    Witness B Δ ((homotopy φ ψ Y c u v).arrow (.path (.ext φ ψ Y c) u v))
  hep : ∀ {l} {Δ : Ctx S n l} {Y c d q}, Above Γ Δ → ExtensionData B Δ φ ψ Y c →
    HasType (B.over ψ) (Δ.ps .weaken) d Y →
    HasType (B.over φ) (Δ.ps .weaken) q (.path Y c d) →
    Witness B Δ (.sigmaExt φ ψ Y (Y.toPoint d) c q)

def Funext.consequences (ax : Funext B Γ φ ψ) : Consequences B Γ φ ψ where
  paths w u v := ((funextRule u v).typed.applyArrow
    (ax.atFamily w (basedPair u).leftData).typed).witness
  hep w h v q := HomotopyExtension.pair h v q
    (ax.atFamily w (HomotopyExtension.data h v q).leftData)

/-- On the boundary the normalized connection is propositionally refl.
Congruence changes both endpoints before applying the normalization law. -/
def boundaryConnection (h : ExtensionData B Γ φ ψ X a)
    (d : Contr (B.over ψ) (Γ.ps .weaken) X)
    (u : HasType B Γ f (.ext φ ψ X a)) (v : HasType B Γ g (.ext φ ψ X a)) :
    Path (B.over φ) (Γ.ps .weaken) (.path X f.openSection g.openSection)
      (.refl a) (.connect X d.term f.openSection g.openSection) := by
  let t := d.typed.restrict h.ctx.wf h.inclusion
  let i := u.openBoundary h.ctx.wf
  let j := v.openBoundary h.ctx.wf
  let k := t.connectSelf h.boundary
  let z := h.boundary.regular.out
  have M : HasType (B.over φ) ((Γ.ps .weaken).snoc X) (d.term.sub TSub.shift) ((X.isContr).sub TSub.shift) := (t.wk z)
  rw [Ty.isContr_sub] at M
  let r := M.connect z.newest (h.boundary.wk z)
  let w := M.connect (i.regular.out.2.1.wk z) z.newest
  have E := r.termCongr (.single h.boundary.regular.ctx (.sym i))
  have F := w.termCongr (.single h.boundary.regular.ctx (.sym j))
  simp only [Tm.connect_sub, Tm.drop_inst, Ty.sub, Ty.drop_inst, Tm.sub] at E F
  let P := Derivation.pathEq (.tyRefl z) i.sym j.sym
  exact k.reverse.convert (.pathEq P (.refl (.introId h.boundary))
    (E.trans (.eqConv F (.tySym (.pathEq (.tyRefl z) i.sym (.refl h.boundary))))))

/-- Use 4.10 on the identity family, now prescribing strict reflexivity. -/
def relativeLine {k : Nat} {Δ : Ctx S n k}
    (r : Consequences B Δ φ ψ) (w : Above Δ Γ)
    (h : ExtensionData B Γ φ ψ X a) (d : Contr (B.over ψ) (Γ.ps .weaken) X)
    (u : HasType B Γ f (.ext φ ψ X a)) (v : HasType B Γ g (.ext φ ψ X a)) :
    Path B Γ (.ext φ ψ X a) f g := by
  have t := ((basedPair u).secondData v).form
  rw [Ty.fromPoint_inst] at t
  let y := d.typed.connect u.openSection v.openSection
  let m := r.hep w t.openExt y (boundaryConnection h d u v).typed
  exact ((r.paths w u v).typed.applyArrow (.fst m.typed)).witness

/-- First use of 4.10. Extend the prescribed boundary towards the
chosen centers, then compare this section to a fresh variable. -/
def makeContraction {k : Nat} {Δ : Ctx S n k}
    (r : Consequences B Δ φ ψ) (w : Above Δ Γ)
    (h : ExtensionData B Γ φ ψ X a) (d : Contr (B.over ψ) (Γ.ps .weaken) X) :
    Contr B Γ (.ext φ ψ X a) := by
  let q := (d.typed.restrict h.ctx.wf h.inclusion).spoke h.boundary
  let center := Derivation.fst (r.hep w h d.center q.back).typed
  let t := h.form
  have s := t.newest
  rw [Ty.sub] at s
  have x := center.wk t
  simp only [Judgment.sub, Ty.sub] at x
  let e := t.extend.rebase (.enter h.ctx.wf ψ)
  have k := d.typed.weaken e
  simp only [Judgment.sub, Ty.isContr_sub] at k
  exact contract center (relativeLine r w.next s.regular.out.openExt k.witness x s)

/-- Proposition 4.11 with the contraction data bound in the object language. -/
def Consequences.funext (r : Consequences B Γ φ ψ) : Funext B Γ φ ψ where
  atFamily w h := by
    let t := (emptyData h.ctx h.family.isContr).form
    have k := h.form.wk t
    simp only [Judgment.sub, Ty.sub] at k
    have c := t.newest
    simp only [Ty.sub, Ty.isContr_sub] at c
    refine Witness.lam ?_
    rw [Ty.isContr_sub, Ty.sub]
    exact makeContraction r w.next k.openExt c.openSection.witness

end Relative
end RSTT.Ordinary
