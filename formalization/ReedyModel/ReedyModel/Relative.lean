import ReedyModel.Criterion
import Diagrams.Split.Stable
import Reedy.Acyclic

/-!
# Weak relative function extensionality, RS 4.6

Use the criterion on the named family, then on the extension over the
universal data. Neither display is assumed to be globally trivial.
-/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.Split
open Transfer Double Families Transfer.Reedy
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {B E X Y V : Double.{u}} {p : Hom E B}

open Families.Extension
variable {I : Cube sig} {D F : Shape I} (h : Shape.Inclusion theory D F)
  {a : Hom (prod X (horiz (shape F))) B}
set_option maxHeartbeats 850000

theorem local_trivial (t : Triv (Sec.drop p a)) (b : Sec p (a.comp (base X (horizontal (inclusion h))))) :
    Triv (Sec.drop (display (horizontal (inclusion h)) p) (name b)) := by
  have he := shape_trivial h t
  unfold Triv
  rw [isReedyTrivialFibration_iff_rlp_monomorphisms] at he ⊢
  apply fromTests
  intro W Z j hj
  exact localized b ((lifting _ _).mpr (he _ hj))

variable {P : Paths p} {Q : Paths (display (horizontal (inclusion h)) p)}

theorem extend_contraction (hp : Fib p) (v : Valid P) (w : Valid Q)
    (b : Sec p (a.comp (base X (horizontal (inclusion h))))) (c : P.Contr a) :
    Nonempty (Q.Contr (name b)) :=
  (Q.contraction_iff _ (shape_fibration h p hp) w).mpr
    (local_trivial h ((P.contraction_iff a hp v).mp ⟨c⟩) b)

theorem universal_contraction (hp : Fib p) (v : Valid P) (w : Valid Q) :
    Nonempty (Weak.Solution (horizontal (inclusion h)) P Q) := by
  let g := Weak.projection (horizontal (inclusion h)) P
  have u := extend_contraction h hp v w (a := (Weak.family (horizontal (inclusion h)) p).comp (over g _))
    ((Weak.boundary (horizontal (inclusion h)) p).pull (over g _)) (Weak.witness (horizontal (inclusion h)) P)
  rw [Extension.name_pull,Weak.generic] at u
  exact u

def relativeSolution (hp : Fib p) (v : Valid P) (w : Valid Q) :
    Weak.Solution (horizontal (inclusion h)) P Q := Classical.choice (universal_contraction h hp v w)

def relativeFunext (hp : Fib p) (v : Valid P) (w : Valid Q)
    (b : Sec p (a.comp (base X (horizontal (inclusion h)))))
    {K : Double.{0}} {j : Hom K (horiz (shape F))}
    (r : Sec P.predicate ((Paths.code p a).comp (base X j))) :
    Weak.arrow Q b r :=
  Weak.relativeFunext (relativeSolution h hp v w) b r

def initialSection {Z : Double.{u}} {q : Hom Z V}
    (f : Hom (prod X (horiz (shape (.empty I)))) V) : Sec q f :=
  ⟨⟨fun z => False.elim z.2.property.2,fun _ _ z => False.elim z.2.property.2⟩,
    Hom.ext fun z => False.elim z.2.property.2⟩

def axiom46 (hp : Fib p) (v : Valid P) (w : Valid Q)
    (b : Sec p (a.comp (base X (horizontal (inclusion h))))) :
    Weak.arrow Q b (P := P) (j := horizontal (inclusion (Shape.Inclusion.ofEmpty (T := theory) F)))
      (initialSection _) :=
  relativeFunext h hp v w b _

theorem axiom46_pull (hp : Fib p) (v : Valid P) (w : Valid Q)
    (b : Sec p (a.comp (base X (horizontal (inclusion h))))) (g : Hom Y X) :
    (axiom46 h hp v w (a := a.comp (over g _)) (b.pull (over g _))).map =
      (axiom46 h hp v w b).map.comp g := by
  exact Weak.relative_pull (relativeSolution h hp v w) b _ g _
    (Hom.ext fun z => False.elim z.2.property.2)

end
end RSTT.Simplicial.Split
