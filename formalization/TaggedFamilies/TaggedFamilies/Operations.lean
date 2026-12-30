import TaggedFamilies.Basic

/-!
# Lifted type formers

Each constructor keeps the original name. Forgetting its tag computes
definitionally to the ordinary operation on split families. Reindexing
uses the same name equalities as in the untagged library.
-/
namespace RSTT.Simplicial.Split.Tagged.Ty
open Transfer Transfer.Double Families Transfer.Reedy
universe u
noncomputable section
variable {X W : Double.{u}}

def unit (X : Double.{u}) : Ty X := ⟨.unit,Split.forget X⟩

def leaf (slot : Nat) (d : Display admissible.{u}) (name : Hom X d.V) : Ty X :=
  ⟨.leaf slot d,name⟩

@[simp] theorem forget_unit (X : Double.{u}) :
    (unit X).forget = TypeOver.unit X := rfl

@[simp] theorem forget_leaf (slot : Nat) (d : Display admissible.{u}) (name : Hom X d.V) :
    (leaf slot d name).forget = (⟨d,name⟩ : TypeOver X) := rfl

theorem leaf_pull (slot : Nat) (d : Display admissible.{u}) (name : Hom X d.V) (g : Hom W X) :
    leaf slot d (name.comp g) = (leaf slot d name).pull g := rfl

variable (A : Ty X) (P : Ty A.total)

def pi : Ty X := ⟨.pi A.tag P.tag,(encode P.name).map⟩
def sigma : Ty X := ⟨.sigma A.tag P.tag,(encode P.name).map⟩
def identity (s t : A.Value) : Ty X := ⟨.identity A.tag,endpoints s t⟩

@[simp] theorem forget_pi : (A.pi P).forget = A.forget.pi P.forget := rfl

@[simp] theorem forget_sigma : (A.sigma P).forget = A.forget.sigma P.forget := rfl

@[simp] theorem forget_identity (s t : A.Value) :
    (A.identity s t).forget = A.forget.identity s t := rfl

variable (g : Hom W X)

theorem unit_pull : unit W = (unit X).pull g := rfl

theorem pi_pull : pi (A.pull g) (P.pull (lift A.d.p A.name g)) = (A.pi P).pull g :=
  congrArg (Ty.mk (A.pi P).tag) (name_pull P.name g)

theorem sigma_pull : sigma (A.pull g) (P.pull (lift A.d.p A.name g)) = (A.sigma P).pull g :=
  congrArg (Ty.mk (A.sigma P).tag) (name_pull P.name g)

theorem id_pull (s t : A.Value) :
    (A.pull g).identity (s.pull g) (t.pull g) = (A.identity s t).pull g := rfl

variable {I : Cube sig} {φ ψ : Shape I} (i : Shape.Inclusion theory φ ψ)
  (Z : Ty (prod X (horiz (shape ψ))))
  (b : (Z.pull (base X (horizontal (inclusion i)))).Value)

def extension : Ty X :=
  ⟨.ext φ ψ Z.tag ⟨i⟩,Extension.name (i := horizontal (inclusion i)) (a := Z.name) b⟩

@[simp] theorem forget_extension :
    (extension i Z b).forget = TypeOver.extension i Z.forget b := rfl

theorem extension_pull :
    extension i (Z.pull (over g _)) (b.pull (over g _)) = (extension i Z b).pull g :=
  congrArg (Ty.mk (extension i Z b).tag)
    (Extension.name_pull (i := horizontal (inclusion i)) (a := Z.name) b g)

end
end RSTT.Simplicial.Split.Tagged.Ty
