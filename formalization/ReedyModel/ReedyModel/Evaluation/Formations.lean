import ReedyModel.Evaluation.AtStage

/-!
# All four type congruences

Both variables of a dependent product use the original prefix in the
premise. For an extension, the family and the boundary term are changed
at different assignments. Their connection is restriction of the
original family to the inner face.
-/
namespace RSTT.Simplicial.Split.Geometry.Graph
open Ordinary Descent Classifying Transfer Transfer.Double Families
noncomputable section
universe u
variable {R : Evaluation.{u}} (h : Graph R)
  {n m : Nat} {B : Base theory.bare n} {Γ : Ctx sig n m}
  {A C : Ty sig n m} {x y x' y' : Tm sig n m}
  {P Q : Ty sig n (m+1)}

theorem pathEq (d : TyEq B Γ A C) (s : TmEq B Γ x x' A) (t : TmEq B Γ y y' A)
    (p : h.reader.coords.TypeEq B Γ A C) (q : h.reader.coords.TermEq B Γ x x' A)
    (r : h.reader.coords.TermEq B Γ y y' A) :
    h.reader.coords.TypeEq B Γ (.path A x y) (.path C x' y') := by
  apply h.typeEq
  intro X e T l k
  cases k with
  | path a b c =>
    exact .path (h.changeType l p d.regular.out.1 d.regular.out.2 a)
      (h.changeTerm l q s.regular.out.2.1 s.regular.out.2.2 a b)
      (h.changeTerm l r t.regular.out.2.1 t.regular.out.2.2 a c)

theorem piEq (d : TyEq B Γ A C) (k : TyEq B (Γ.snoc A) P Q)
    (p : h.reader.coords.TypeEq B Γ A C) (q : h.reader.coords.TypeEq B (Γ.snoc A) P Q) :
    h.reader.coords.TypeEq B Γ (.pi A P) (.pi C Q) := by
  apply h.typeEq
  intro X e T l v
  cases v with
  | pi a b =>
    exact .pi (h.changeType l p d.regular.out.1 d.regular.out.2 a)
      (h.changeType (h.snoc d.regular.ctx.wf l a) q k.regular.out.1 k.regular.out.2 b)

theorem sigmaEq (d : TyEq B Γ A C) (k : TyEq B (Γ.snoc A) P Q)
    (p : h.reader.coords.TypeEq B Γ A C) (q : h.reader.coords.TypeEq B (Γ.snoc A) P Q) :
    h.reader.coords.TypeEq B Γ (.sigma A P) (.sigma C Q) := by
  apply h.typeEq
  intro X e T l v
  cases v with
  | sigma a b =>
    exact .sigma (h.changeType l p d.regular.out.1 d.regular.out.2 a)
      (h.changeType (h.snoc d.regular.ctx.wf l a) q k.regular.out.1 k.regular.out.2 b)

theorem extEq {I : Cube sig} {φ ψ : Shape I} {P Q : Ty sig (n+1) m} {a b}
    (i : Shape.Inclusion theory φ ψ) (w : WFContext B Γ)
    (k : TyEq (B.over ψ) (Γ.ps .weaken) P Q) (t : TmEq (B.over φ) (Γ.ps .weaken) a b P)
    (p : h.reader.coords.TypeEq (B.over ψ) (Γ.ps .weaken) P Q)
    (q : h.reader.coords.TermEq (B.over φ) (Γ.ps .weaken) a b P) :
    h.reader.coords.TypeEq B Γ (.ext φ ψ P a) (.ext φ ψ Q b) := by
  apply h.typeEq
  intro X e T l v
  cases v with
  | ext j s u =>
    exact .ext i (h.changeType (h.over w.wf l ψ) p k.regular.out.1 k.regular.out.2 s)
      (h.changeTerm (h.over w.wf l φ) q t.regular.out.2.1 t.regular.out.2.2
        (h.boundary w.wf j s) u)

end
end RSTT.Simplicial.Split.Geometry.Graph
