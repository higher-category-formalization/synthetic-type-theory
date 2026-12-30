import TriangulatedModel.PhoaTerms

/-!
# The normal form and unary estimates as internal sections

Both products quantify over the actual interval function display.
The order coordinates are identity types and the pair of estimates
is the dependent sum with constant second component.
-/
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

abbrev form (f : (fn X).Value) (i : X ⟶ interval) :=
  Id (atArg f i) (join (atArg f (lo X)) (meet (atArg f (hi X)) i))

abbrev low (f : (fn X).Value) (i : X ⟶ interval) :=
  Le (meet (atArg f (hi X)) i) (atArg f i)

abbrev high (f : (fn X).Value) (i : X ⟶ interval) :=
  Le (atArg f i) (atArg f (hi X))

abbrev both (f : (fn X).Value) (i : X ⟶ interval) :=
  (low f i).sigma ((high f i).pull (low f i).projection)

theorem lower_bound (f : (fn X).Value) (i : X ⟶ interval) :
    meet (meet (atArg f (hi X)) i) (atArg f i) = meet (atArg f (hi X)) i := by
  rw [equation f i,joinComm,meetAbsorb]

theorem upper_bound (f : (fn X).Value) (i : X ⟶ interval) :
    meet (atArg f i) (atArg f (hi X)) = atArg f i := by
  rw [equation f i,meetComm,meetDistrib,meetComm (atArg f (hi X)) (atArg f (lo X)),ordered,
    ← meetAssoc,leSelf]

def proofAt (f : (fn X).Value) (i : X ⟶ interval) : (form f i).Value :=
  proof _ _ (equation f i)

def lowAt (f : (fn X).Value) (i : X ⟶ interval) : (low f i).Value :=
  proof _ _ (lower_bound f i)

def highAt (f : (fn X).Value) (i : X ⟶ interval) : (high f i).Value :=
  proof _ _ (upper_bound f i)

def pack {A B : Family X} (a : A.Value) (b : B.Value) :
    (A.sigma (B.pull A.projection)).Value :=
  A.pack _ a ⟨b.val,by
    change _ ≫ B.d.p = A.graph a ≫ A.projection ≫ B.name
    rw [b.2,Family.graph_projection_assoc]⟩

def boundAt (f : (fn X).Value) (i : X ⟶ interval) : (both f i).Value :=
  pack (lowAt f i) (highAt f i)

def variableAt (X : Cubes.{u}) : (fn (fn X).total).Value :=
  ⟨(fn X).coord,by
    exact (fn X).square.w.trans (eq_of_heq (Family.mk.inj (fn_pull (fn X).projection)).2).symm⟩

abbrev domain (X : Cubes.{u}) := (fn X).total
abbrev args (X : Cubes.{u}) := first (domain X)
abbrev function (X : Cubes.{u}) := change (variableAt X) (I (domain X)).projection
abbrev argument (X : Cubes.{u}) := topVar (domain X)

abbrev normalType (X : Cubes.{u}) :=
  (fn X).pi ((I (domain X)).pi (form (function X) (argument X)))
abbrev unaryType (X : Cubes.{u}) :=
  (fn X).pi ((I (domain X)).pi (both (function X) (argument X)))

def normalTerm (X : Cubes.{u}) : (normalType X).Value :=
  (fn X).lam _ ((I (domain X)).lam _ (proofAt (function X) (argument X)))

def unaryTerm (X : Cubes.{u}) : (unaryType X).Value :=
  (fn X).lam _ ((I (domain X)).lam _ (boundAt (function X) (argument X)))

theorem normalBeta (X : Cubes.{u}) :
    (I (domain X)).body _ ((fn X).body _ (normalTerm X)) =
      proofAt (function X) (argument X) := by
  rw [normalTerm,Family.beta,Family.beta]

theorem unaryBeta (X : Cubes.{u}) :
    (I (domain X)).body _ ((fn X).body _ (unaryTerm X)) =
      boundAt (function X) (argument X) := by
  rw [unaryTerm,Family.beta,Family.beta]

end A2.Phoa
end RSTT.Triangulated.Context
