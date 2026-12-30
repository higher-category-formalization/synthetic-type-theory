import TriangulatedModel.PhoaChange

/-! # Function equality from two endpoint identity proofs in the split model -/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory

namespace A2.Phoa
variable {X Y : Cubes.{u}}

abbrev pointwise (f g : (fn X).Value) (i : X ⟶ interval) :=
  Id (atArg f i) (atArg g i)

theorem pointwise_pull (f g : (fn X).Value) (i : X ⟶ interval) (p : Y ⟶ X) :
    pointwise (change f p) (change g p) (p ≫ i) = (pointwise f g i).pull p := by
  rw [pointwise,app_pull,app_pull,id_pull]

theorem agree (f g : (fn X).Value) (i : X ⟶ interval) (p : Y ⟶ X)
    (h : ((pointwise f g i).pull p).Value) :
    atArg (change f p) (p ≫ i) = atArg (change g p) (p ≫ i) := by
  rw [← pointwise_pull] at h
  exact equal _ _ h

variable (f g : (fn X).Value)

abbrev starts := pointwise f g (lo X)
abbrev ends := (pointwise f g (hi X)).pull (starts f g).projection
abbrev forget := (ends f g).projection ≫ (starts f g).projection

theorem start_agrees :
    atArg (change f (forget f g)) (lo _) = atArg (change g (forget f g)) (lo _) := by
  have h : ((starts f g).pull (forget f g)).Value :=
    ⟨(ends f g).projection ≫ (starts f g).coord,by
      change (_ ≫ _) ≫ (starts f g).d.p = (_ ≫ _) ≫ (starts f g).name
      rw [Category.assoc,(starts f g).square.w,Category.assoc]⟩
  exact agree f g (lo X) (forget f g) h

theorem finish_agrees :
    atArg (change f (forget f g)) (hi _) = atArg (change g (forget f g)) (hi _) := by
  have h : ((pointwise f g (hi X)).pull (forget f g)).Value :=
    ⟨(ends f g).coord,by
      change _ ≫ (ends f g).d.p = (_ ≫ _) ≫ (pointwise f g (hi X)).name
      rw [(ends f g).square.w,Category.assoc]
      rfl⟩
  exact agree f g (hi X) (forget f g) h

theorem read_functions : change f (forget f g) = change g (forget f g) :=
  determined (start_agrees f g) (finish_agrees f g)

abbrev same := (fn (ends f g).total).identity (change f (forget f g)) (change g (forget f g))
abbrev detect := (starts f g).pi ((ends f g).pi (same f g))

def identityProof : (same f g).Value := by
  rw [same,read_functions]
  exact (fn _).refl _

def detection : (detect f g).Value :=
  (starts f g).lam _ ((ends f g).lam _ (identityProof f g))

variable (X : Cubes.{u})
abbrev comparisons := domain (domain X)
abbrev firstVar := change (variableAt X) (fn (domain X)).projection
abbrev nextVar := variableAt (domain X)
abbrev orderedBody := Le (atArg (variableAt X) (lo _)) (atArg (variableAt X) (hi _))
abbrev orderedType := (fn X).pi (orderedBody X)
abbrev detectType := (fn X).pi ((fn (domain X)).pi (detect (firstVar X) (nextVar X)))

def orderedTerm : (orderedType X).Value := (fn X).lam _ (proof _ _ (ordered (variableAt X)))
def detectTerm : (detectType X).Value :=
  (fn X).lam _ ((fn (domain X)).lam _ (detection (firstVar X) (nextVar X)))

abbrev principleType := (orderedType X).sigma ((detectType X).pull (orderedType X).projection)
def principleTerm : (principleType X).Value := pack (orderedTerm X) (detectTerm X)

theorem detectBeta : (fn (domain X)).body _ ((fn X).body _ (detectTerm X)) =
    detection (firstVar X) (nextVar X) := by
  rw [detectTerm,Family.beta,Family.beta]

theorem principleFirst :
    (orderedType X).first _ (principleTerm X) = orderedTerm X :=
  Family.first_beta _ _ _ _

theorem principleSecond :
    ((orderedType X).second _ (principleTerm X)).val = (detectTerm X).val :=
  Family.second_beta _ _ _ _

end A2.Phoa
end RSTT.Triangulated.Context
