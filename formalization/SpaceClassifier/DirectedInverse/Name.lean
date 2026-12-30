import DirectedInverse.Ends
import DirectedInverse.Size
import DirectedUniverse.Action

/-!
# A map from functions to arrows with strict endpoints

Classify the universal weighted limit after simultaneous alignment along
both endpoints. Substitution of the parameter is precomposition.
-/
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Inverse
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Families.Covariant Transfer.Geometric
universe u v w r
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000


variable {Γ : Double.{u+1}} {a b : Hom Γ Spaces.{u}}
  (f : Hom (total a) (total b)) (e : (proj b).comp f = proj a)

def chosenSlots (e : (proj b).comp f = proj a) :=
  Align.realign (alignment f e) (image Γ)
    (slots ((decode a).present tests.smallFamily) ((decode b).present tests.smallFamily) e)

def classify (e : (proj b).comp f = proj a) : Classification (display f (proj b)) pointed :=
  tests.classify (chosenSlots f e) (closed (pass a) (pass b) e)

def line (e : (proj b).comp f = proj a) := (classify f e).name

def tag (e : (proj b).comp f = proj a) := (classify f e).tag

theorem over (e : (proj b).comp f = proj a) :
    pointed.comp (tag f e) = (line f e).comp (display f (proj b)) := (classify f e).comm

theorem prescribed (e : (proj b).comp f = proj a) :
    (line f e).comp (ends Γ) = join a b :=
  Hom.ext fun z => Subtype.ext (Hom.at (Align.names (alignment f e) (image Γ)
    (slots ((decode a).present tests.smallFamily) ((decode b).present tests.smallFamily) e)) z)

theorem initial (e : (proj b).comp f = proj a) :
    (line f e).comp (pinAt Γ 0) = a :=
  congrArg (fun h => Hom.comp h (leftSide Γ)) (prescribed f e)

theorem final (e : (proj b).comp f = proj a) :
    (line f e).comp (pinAt Γ 1) = b :=
  congrArg (fun h => Hom.comp h (rightSide Γ)) (prescribed f e)

abbrev raw := (Sec.var generic.{u} tests.inclusion).map

theorem side_elements (e : (proj b).comp f = proj a) :
    raw.comp ((tag f e).comp (sideTag f)) = (Sec.var generic (boundary a b)).map :=
  Align.tags (alignment f e) (image Γ)
    (slots ((decode a).present tests.smallFamily) ((decode b).present tests.smallFamily) e)

theorem tagged_first (e : (proj b).comp f = proj a) :
    (tag f e).comp (first f) = (decode a).tag :=
  Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at
    ((congrArg (line f e).comp (side_comm f e)).trans
      (congrArg (fun d => Hom.comp d (Sec.drop generic (boundary a b))) (prescribed f e)))
    ((leftEmb a b).app z)) (Hom.at (side_elements f e) ((leftEmb a b).app z)))

theorem tagged_last (e : (proj b).comp f = proj a) :
    (tag f e).comp (last f) = (decode b).tag :=
  Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at
    ((congrArg (line f e).comp (side_comm f e)).trans
      (congrArg (fun d => Hom.comp d (Sec.drop generic (boundary a b))) (prescribed f e)))
    ((rightEmb a b).app z)) (Hom.at (side_elements f e) ((rightEmb a b).app z)))

def chosenLift (e : (proj b).comp f = proj a) :=
  curry ((tag f e).comp (cylinder f))

theorem starts (e : (proj b).comp f = proj a) :
    (atEnd _ 0).comp (chosenLift f e) = (decode a).tag :=
  (at_curry _ _).trans (tagged_first f e)

theorem finishes (e : (proj b).comp f = proj a) :
    (atEnd _ 1).comp (chosenLift f e) = (decode b).tag.comp f :=
  (at_curry _ _).trans ((congrArg (tag f e).comp (cylinder_one f)).trans
    (congrArg (fun d => Hom.comp d f) (tagged_last f e)))

theorem lies (e : (proj b).comp f = proj a) :
    (postAt intervalObject pointed).comp (chosenLift f e) =
      (curry (line f e)).comp (proj a) := by
  rw [← curry_pre]
  change curry (pointed.comp ((tag f e).comp (cylinder f))) = _
  apply congrArg curry
  exact (congrArg (fun d => Hom.comp d (cylinder f)) (over f e)).trans
    (congrArg (line f e).comp (congrArg (fun z => Families.over z intervalObject) e))

end
end RSTT.Simplicial.DirectedUniverse.Inverse
