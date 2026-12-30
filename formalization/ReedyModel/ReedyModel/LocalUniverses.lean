import ReedyModel.PathChoice
import Diagrams.Split.Cones
import Reedy.Acyclic

/-! The display predicate for Reedy local universes and its closure properties. -/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.Split
open Transfer Double Families Transfer.Reedy
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {B E X Y V : Double.{u}} {p : Hom E B}

abbrev admissible : Rule.{u} := fun f => Fib f
abbrev model := split admissible.{u}
abbrev TypeOver := Family admissible.{u}

def paths (D : Display admissible.{u}) : Paths D.p := chosenPaths D.ok

theorem paths_valid (D : Display admissible.{u}) : Valid (paths D) :=
  chosenPaths_valid D.ok

def basedJ (D M : Display admissible.{u}) : (paths D).Solution M.p :=
  (paths_valid D).solution M.ok

theorem function_fib {q : Hom Y V} (hp : Fib p) (hq : Fib q) :
    Fib (function p q) :=
  dependent_fib (pull_fibration _ _ hp) (pull_fibration _ _ hq)

set_option maxHeartbeats 650000 in
theorem sum_fib {q : Hom Y V} (hp : Fib p) (hq : Fib q) : Fib (sum p q) :=
  isReedyFibration_comp (pull_fibration q (ev p V) hq) (pull_fibration p (proj p V) hp)

namespace TypeOver

def unit (X : Double.{u}) : TypeOver X :=
  ⟨⟨terminal,terminal,.id _, by
    change IsReedyFibration (𝟙 (obj terminal.{u}))
    rw [isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp]
    exact fun _ _ _ _ => inferInstance⟩,forget X⟩

def star (X : Double.{u}) : (unit X).Value := ⟨forget X,rfl⟩

variable (A : TypeOver X) (C : TypeOver A.total)

def pi : TypeOver X :=
  ⟨⟨_,_,function A.d.p C.d.p,function_fib A.d.ok C.d.ok⟩,(encode C.name).map⟩

def sigma : TypeOver X :=
  ⟨⟨_,_,sum A.d.p C.d.p,sum_fib A.d.ok C.d.ok⟩,(encode C.name).map⟩

def identity (s t : A.Value) : TypeOver X :=
  ⟨⟨_,_,(paths A.d).q,(paths_valid A.d).endpoints⟩,endpoints s t⟩

def contractible : TypeOver X :=
  ⟨⟨_,_,(paths A.d).predicate,sum_fib A.d.ok
    (function_fib A.d.ok (paths_valid A.d).endpoints)⟩,Paths.code _ A.name⟩

theorem projection_fib : Fib A.projection := pull_fibration _ _ A.d.ok

variable (g : Hom Y X)
theorem pi_pull : pi (A.pull g) (C.pull (lift A.d.p A.name g)) = (pi A C).pull g :=
  congrArg (Family.mk (pi A C).d) (name_pull C.name g)

theorem sigma_pull : sigma (A.pull g) (C.pull (lift A.d.p A.name g)) = (sigma A C).pull g :=
  congrArg (Family.mk (sigma A C).d) (name_pull C.name g)

theorem id_pull (s t : A.Value) :
    identity (A.pull g) (s.pull g) (t.pull g) = (identity A s t).pull g := rfl

theorem contractible_pull :
    contractible (A.pull g) = (contractible A).pull g :=
  congrArg (Family.mk (contractible A).d) (Paths.code_pull _ _ _)

variable {I : Cube sig} {D F : Shape I} (i : Shape.Inclusion theory D F)
  (Z : TypeOver (prod X (horiz (shape F))))
  (b : (Z.pull (base X (horizontal (inclusion i)))).Value)

def extension : TypeOver X :=
  ⟨⟨_,_,Extension.display (horizontal (inclusion i)) Z.d.p,shape_fibration i _ Z.d.ok⟩,
    Extension.name (i := horizontal (inclusion i)) (a := Z.name) b⟩

theorem extension_pull :
    extension i (Z.pull (over g _)) (b.pull (over g _)) = (extension i Z b).pull g :=
  congrArg (Family.mk (extension i Z b).d)
    (Extension.name_pull (i := horizontal (inclusion i)) (a := Z.name) b g)

end TypeOver

end
end RSTT.Simplicial.Split
