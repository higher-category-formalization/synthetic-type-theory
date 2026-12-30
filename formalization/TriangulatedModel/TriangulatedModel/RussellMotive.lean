import TriangulatedModel.BasedStability
import TriangulatedModel.CodeTerms
import TriangulatedModel.SplitStability

/-!
# Universe-valued motives

The motive for splitting is a function from a sum into the universe.
The motive for based induction is a curried function of the second
endpoint and its path. A value of either function names the entire
family of results, so these definitions make no choice of a motive
outside the model.
-/
open CategoryTheory Limits TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context.Family
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {Γ Δ : Cubes.{u+1}} (A : Family Γ) (C : Family A.total)

abbrev classifiers := A.pi (universeType A.total)
abbrev classifierValue (m : A.classifiers.Value) := decode (A.body (universeType A.total) m)

theorem classifiers_pull (f : Δ ⟶ Γ) : (A.pull f).classifiers = A.classifiers.pull f := by
  unfold classifiers
  rw [← pi_pull,universe_pull]

variable (m : (A.sigma C).classifiers.Value)

abbrev splitResult := (A.sigma C).classifierValue m
abbrev splitType := A.pi (C.pi ((A.splitResult C m).pull (A.packMap C)))

def curriedSplit (s : (A.sigma C).Value) (k : (A.splitType C m).Value) :
    ((A.splitResult C m).pull ((A.sigma C).graph s)).Value :=
  A.splitAt C _ (C.body _ (A.body _ k)) s

theorem curriedSplit_beta (t : A.Value) (b : (C.pull (A.graph t)).Value)
    (k : (A.splitType C m).Value) :
    (A.curriedSplit C m (A.pack C t b) k).val =
      C.pair (A.graph t) b ≫ (C.body _ (A.body _ k)).val :=
  A.splitAt_beta _ _ _ _ _

variable (a : A.Value)

theorem dependent_pull (f : Δ ⟶ Γ) :
    (A.pull f).dependent (substitute a f) = (A.dependent a).pull (A.lift f) := by
  apply congrArg (Family.mk A.d.identity)
  apply pullback.hom_ext (f := A.d.p) (g := A.d.p)
  · change ((A.pull f).dependent (substitute a f)).name ≫ Identity.left (A.pull f).d.p =
      (A.lift f ≫ (A.dependent a).name) ≫ Identity.left A.d.p
    rw [dep_left,Category.assoc,dep_left,lift_projection_assoc]
    rfl
  · change ((A.pull f).dependent (substitute a f)).name ≫ Identity.right (A.pull f).d.p =
      (A.lift f ≫ (A.dependent a).name) ≫ Identity.right A.d.p
    rw [dep_right,Category.assoc,dep_right,lift_coord]

abbrev motive := A.pi (A.dependent a).classifiers
abbrev readMotive (x : (A.motive a).Value) :=
  (A.dependent a).classifierValue (A.body (A.dependent a).classifiers x)

theorem motive_pull (f : Δ ⟶ Γ) :
    (A.pull f).motive (substitute a f) = (A.motive a).pull f := by
  unfold motive
  rw [← pi_pull,dependent_pull,classifiers_pull]

abbrev withMotive := A.pull (A.motive a).projection
abbrev fixedPoint := substitute a (A.motive a).projection

def genericMotive : ((A.withMotive a).motive (A.fixedPoint a)).Value :=
  ⟨(A.motive a).coord,by
    change (A.motive a).coord ≫ (A.motive a).d.p =
      ((A.withMotive a).motive (A.fixedPoint a)).name
    exact (A.motive a).square.w.trans (eq_of_heq (Family.mk.inj
      (A.motive_pull a (A.motive a).projection)).2).symm⟩

abbrev Jfamily := (A.withMotive a).readMotive (A.fixedPoint a) (A.genericMotive a)
abbrev Jbranch := (A.Jfamily a).pull ((A.withMotive a).atRefl (A.fixedPoint a))
abbrev withBranch := (A.withMotive a).pull (A.Jbranch a).projection
abbrev fixedPoint' := substitute (A.fixedPoint a) (A.Jbranch a).projection
abbrev Jchange := (A.withMotive a).basedLift (A.fixedPoint a) (A.Jbranch a).projection
abbrev Jtarget := (A.Jfamily a).pull (A.Jchange a)

def atBranch (M : Family (A.dependent a).total) :
    let P := M.pull (A.atRefl a)
    ((M.pull (A.basedLift a P.projection)).pull
      ((A.pull P.projection).atRefl (substitute a P.projection))).Value := by
  let P := M.pull (A.atRefl a)
  let f := P.projection
  refine ⟨P.coord,P.square.w.trans ?_⟩
  change f ≫ A.atRefl a ≫ M.name = _ ≫ A.basedLift a f ≫ M.name
  rw [← Category.assoc _ (A.basedLift a f),basedLift_refl,Category.assoc]

def genericBranch :
    ((A.Jtarget a).pull ((A.withBranch a).atRefl (A.fixedPoint' a))).Value :=
  (A.withMotive a).atBranch (A.fixedPoint a) (A.Jfamily a)

abbrev Jresult :=
  (A.withBranch a).pi (((A.withBranch a).dependent (A.fixedPoint' a)).pi (A.Jtarget a))

abbrev indType := (A.motive a).pi ((A.Jbranch a).pi (A.Jresult a))

def indTerm : (A.indType a).Value :=
  (A.motive a).lam _ ((A.Jbranch a).lam _ ((A.withBranch a).lam _
    (((A.withBranch a).dependent (A.fixedPoint' a)).lam _
      ((A.withBranch a).basedJ (A.fixedPoint' a) (A.Jtarget a) (A.genericBranch a)))))

def evaluateInd (k : (A.indType a).Value) : (A.Jtarget a).Value :=
  ((A.withBranch a).dependent (A.fixedPoint' a)).body _
    ((A.withBranch a).body _ ((A.Jbranch a).body _ ((A.motive a).body _ k)))

theorem indTerm_beta :
    substitute (A.evaluateInd a (A.indTerm a)) ((A.withBranch a).atRefl (A.fixedPoint' a)) =
      A.genericBranch a := by
  rw [evaluateInd,indTerm,beta,beta,beta,beta]
  exact (A.withBranch a).basedJ_beta _ _ _

end RSTT.Triangulated.Context.Family
