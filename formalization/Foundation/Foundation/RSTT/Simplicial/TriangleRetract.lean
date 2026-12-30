import Foundation.RSTT.Ordinary.Derived.Diagram
import Foundation.RSTT.Simplicial.Square

/-!
# RS v5, Proposition 3.6

Diagrams on the triangle are a retract of diagrams on the square.
The second branch evaluates the original point p. The first evaluates
its diagonal projection. They agree under the conjunction of the guards.
-/
namespace RSTT.Simplicial.TriangleRetract

variable {decls : List (Arity sig)}
open Ordinary

variable {n m : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A : Ty sig n m} {f : Tm sig n m} {p : Point sig n}

abbrev square := (simplex 1).product (simplex 1)

def inclusion : Shape.Inclusion theory (simplex 2) square := ⟨.conj .truth .truth⟩

def diag (p : Point sig n) : Point sig n := .pair p.fst p.fst

def diagMember (w : WF B.cube B.faces) (hp : Typed B.cube p (power 2)) :
    Holds B ((simplex 2).atPoint (diag p)) :=
  ⟨w, .relCongr (S := sig) () (.symm (.betaSnd hp.fst hp.fst))
    (.symm (.betaFst hp.fst hp.fst)) (leRefl hp.fst)⟩

/-- In the overlap only, ⟨π₁p,π₁p⟩ ≡ p. Pair η alone would give
⟨π₁p,π₂p⟩ ≡ p. The change of second coordinate uses antisymmetry. -/
def diagEq (hp : Typed B.cube p (power 2))
    (h : Holds B (.conj (le p.fst p.snd) (le p.snd p.fst))) :
    Holds B (.eq (diag p) p) :=
  ⟨h.context, .trans (.pairCongr hp.fst hp.fst (.refl hp.fst)
    (leAntisymm h.proof.left h.proof.right)) (.symm (.eta hp))⟩

/-- No square extension of f is assumed. Both membership proofs and the
point comparison live in the same ambient context with its overlap added. -/
def branches (u : HasType B Γ f (.diagram (simplex 2) A)) (hp : Typed B.cube p (power 2)) :
    Branches B Γ (le p.fst p.snd) (le p.snd p.fst) (.eval f (diag p)) (.eval f p) A := by
  let w := u.regular.ctx
  let l := leForm hp.fst hp.snd
  let r := leForm hp.snd hp.fst
  let v := Diagram.eval u (.pair hp.fst hp.fst) (diagMember (B := B) w.wf hp)
  refine ⟨⟨w.wf, leTotal hp.fst hp.snd⟩, v.regular.out, v.addHyp w l, ?_, ?_⟩
  · exact Diagram.eval (u.addHyp w r) hp (bySlot (w.wf.cons r) .here)
  · let U := B.add (.conj (le p.fst p.snd) (le p.snd p.fst))
    let h : Holds U (.conj (le p.fst p.snd) (le p.snd p.fst)) :=
      bySlot (w.wf.cons (.conj l r)) .here
    exact Diagram.evalEq (u.addHyp w (.conj l r)) (.pair hp.fst hp.fst) hp
      (diagMember (B := U) h.context hp) ⟨h.context, h.proof.right⟩ (diagEq hp h)

def paste (f : Tm sig n m) (p : Point sig n) : Tm sig n m :=
  .glue (le p.fst p.snd) (le p.snd p.fst) (.eval f (diag p)) (.eval f p)

def extend (f : Tm sig n m) : Tm sig n m :=
  .extLam square (paste (f.ps .weaken) (.var 0))

def restrict (f : Tm sig n m) : Tm sig n m :=
  .extLam (simplex 2) f.openSection

def extendTyped (u : HasType B Γ f (.diagram (simplex 2) A)) :
    HasType B Γ (extend f) (.diagram square A) :=
  .shapeLam u.regular.ctx (branches (Diagram.enter u square) (.var 0)).paste

def restrictTyped (u : HasType B Γ f (.diagram square A)) :
    HasType B Γ (restrict f) (.diagram (simplex 2) A) :=
  .shapeLam u.regular.ctx (u.openSection.restrict u.regular.ctx.wf inclusion)

/-- Restrict the generic β equation to Δ². The second guard holds there. -/
def restrictExtend (u : HasType B Γ f (.diagram (simplex 2) A)) :
    TmEq B Γ (restrict (extend f)) f (.diagram (simplex 2) A) := by
  let w := u.regular.ctx
  let b := (branches (Diagram.enter u square) (.var 0)).paste
  let e := (Diagram.openBeta w b).restrict w.wf inclusion
  let r := (branches (Diagram.enter u (simplex 2)) (.var 0)).betaR
    (genericMember w.wf (simplex 2))
  let d := (extendTyped u).openSection.restrict w.wf inclusion
  exact Diagram.eqOfOpen (restrictTyped (extendTyped u)) u
    (.trans (Diagram.openBeta w d) (.trans e r))

theorem restrict_sub {k : Nat} (f : Tm sig n m) (σ : TSub sig n m k) :
    (restrict f).sub σ = restrict (f.sub σ) := by
  simp only [restrict, Tm.sub, Tm.openSection_sub]

/-- Both maps and the retraction equation in the object language. -/
def retract (c : IsType B Γ A) :
    JudgmentalRetract B Γ (.diagram (simplex 2) A) (.diagram square A)
      (.lam (extend (.var 0))) (.lam (restrict (.var 0))) := by
  let l := Derivation.snoc c.regular.ctx (Diagram.form (simplex 2) c)
  let r := Derivation.snoc c.regular.ctx (Diagram.form square c)
  have u : HasType B _ (.var 0) ((Ty.diagram (simplex 2) A).sub TSub.shift) := .var l 0
  have v : HasType B _ (.var 0) ((Ty.diagram square A).sub TSub.shift) := .var r 0
  rw [Ty.diagram_sub] at u v
  refine .ofBodies ?_ ?_ ?_
  · rw [Ty.diagram_sub]
    exact extendTyped u
  · rw [Ty.diagram_sub]
    exact restrictTyped v
  · rw [restrict_sub, Ty.diagram_sub]
    exact restrictExtend u

end RSTT.Simplicial.TriangleRetract
