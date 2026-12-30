import TriangulatedModel.PhoaPrinciple
import FlatParameters.PhoaPrinciple

/-! Use the original raw types as arguments to the model's elaboration graph. -/
open CategoryTheory TinyInterval.Derived
open RSTT RSTT.Triangulated RSTT.Triangulated.Context
open RSTT.FlatParameters RSTT.FlatParameters.Derivation
open RSTT.FlatParameters.Derivation.GluingHorn
open A2.Phoa

noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section
variable {X : Cubes.{u+1}} {Γ : Env} (G : Scope.Frame Γ X)

example : Russell.Elab (.ty G (Phoa.normal 0) (normalType X)
    ((A2.small.pi A2.small).pi (A2.small.pi A2.small.identity))) :=
  normalElab G

example : Russell.Elab (.ty G (GluingHorn.unary 0) (unaryType X)
    ((A2.small.pi A2.small).pi (A2.small.pi (A2.small.identity.sigma A2.small.identity)))) :=
  unaryElab G

example : Russell.Elab (.ty G (Phoa.phoa 0) (principleType X)
    (((A2.small.pi A2.small).pi A2.small.identity).sigma
      ((A2.small.pi A2.small).pi ((A2.small.pi A2.small).pi
        (A2.small.identity.pi (A2.small.identity.pi (A2.small.pi A2.small).identity)))))) :=
  principleElab G

example : (principleType X).Value := principleTerm X
example : (normalType X).Value := normalTerm X
example : (unaryType X).Value := unaryTerm X
end

section
variable {X Y : Cubes.{u}} (p : Y ⟶ X)

example : power.obj interval.{u} ≅ A2.twoSimplex := A2.Phoa.iso
example (f : (fn X).Value) : change f p = (arrows Y).symm (p ≫ arrows X f) := by
  rw [← arrows_pull,Equiv.symm_apply_apply]

example (f : (fn X).Value) (i : X ⟶ interval) :
    atArg f i = A2.join (atArg f (A2.lo X)) (A2.meet (atArg f (A2.hi X)) i) :=
  equation f i

example : (normalTerm Y).val = p ≫ (normalTerm X).val :=
  eq_of_heq (Element.mk.inj (normalTerm_pull p)).2

example : (unaryTerm Y).val = p ≫ (unaryTerm X).val :=
  eq_of_heq (Element.mk.inj (unaryTerm_pull p)).2
end

example : Judges Env.empty Phoa.impliesCut (TT.Form.arr Phoa.phoa innerCut 0) :=
  Phoa.impliesCutTyped _

example {Γ : Env} {v : TT.Expr} (h : Judges Γ v (Phoa.normal 0)) :
    Judges Γ (cutSquare (Phoa.ofNormal v)) (innerCut 0) :=
  Phoa.innerCutOfNormal h
