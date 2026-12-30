import FlatParameters.MarkedLines

/-! Open linewise derivations. The only marked data used at a product line are its two coordinate restrictions. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction
open GlueLift (atLines decoratedOn projections ordinate bindTests markMap)
open RelativeGluing (atEach graph product family glued)
open GluingHorn (mapTo)
set_option maxRecDepth 32000
set_option maxHeartbeats 5900000

namespace Variables
def i := free 0
def b := free 1
def m := free 2
def s := free 3
def l := free 4
def law := free 5
def x := free 6
def f := free 7
def g := free 8
def h := free 9
def sf := free 10
def sg := free 11
def selection := free 12
def compare := free 13

def scope (rule : Form) :=
  ([decoratedOn i b m x f g h 12,atEach x s g 11,atEach x s f 10,
    RelativeGluing.familyMap x f g 9,arr x (U 0) 8,arr x (U 0) 7,U 1 6,
    rule 5,GlueLift.pred i 4,arr (U 0) (U 0) 3,GlueLift.mapType i 2,i 1,U 0 0] :
    List Expr).foldr (fun y u => Scope.bind u y) Scope.empty

def base := product x i
def gluing := family x i b f g h
def liftScope := scope (lineLift i b m s l)
def projScope := (scope (linePreserves i b m s l)).bind (atLines i base l gluing 13)
def resultAt (v : Form) :=
  let u := projections i v
  let k := four law (mapTo i f u) (mapTo i g u) (mapTo i h u) (ordinate i v)
  three k (mapTo i sf u) (mapTo i sg u) (app selection v)
def lifts := lam (arr i base) resultAt
def projectsOn := lam (arr i base) fun v => app (resultAt v) (app compare v)
def target := lam base fun z => app g (fst z)
def fiberProjection := lam base fun z =>
  lam (glued (app f (fst z)) (app g (fst z)) (app h (fst z)) (eq (snd z) b)) fst
def conclusion := atLines i base l gluing
def projectsTo := markMap i m base gluing target fiberProjection

def valid (sc : Scope) (a t : Expr) := (check (colimits 100) sc (embed a) t).isSome
theorem checkOpen {σ : Scope} {u t : Expr} (h : valid σ u t) :
    Every σ.env u t := by
  have z := ((check (colimits 100) σ (embed u) t).get h).down
  rw [raw_embed] at z
  exact z

def v := free 13
def n := free 14
def input := arr i base
def pre (v : Form) :=
  let u := projections i v
  let k := four law (mapTo i f u) (mapTo i g u) (mapTo i h u) (ordinate i v)
  two k (mapTo i sf u) (mapTo i sg u)
def restricted (v : Form) :=
  let u := projections i v
  RelativeGluing.glueAt i (mapTo i f u) (mapTo i g u) (mapTo i h u)
    (GlueLift.zeros i b (ordinate i v))
def supplied (v : Form) :=
  let u := projections i v
  let a := mapTo i f u
  let c := mapTo i g u
  GlueLift.result i b a c (mapTo i h u) (app m a) (app m c) (GlueLift.zeros i b (ordinate i v))
def inputLift := liftScope.bind (input 13)
def ready := arr (supplied v) (app l (restricted v))
theorem prepareLift : Every inputLift.env (pre v 14) (ready 14) :=
  checkOpen (σ:=inputLift) (by unfold valid; decide +kernel)
theorem selectedLift : Every inputLift.env (app selection v 14) (supplied v 14) :=
  checkOpen (σ:=inputLift) (by unfold valid; decide +kernel)
def rawLift := all input fun v => app l (restricted v)
theorem rawLiftReady : Every liftScope.env (lifts 13) (rawLift 13) :=
  .lam (checkOpen (σ:=liftScope) (t:=.univ 1) (u:=input 13) (by unfold valid; decide +kernel))
    (prepareLift.app selectedLift)
theorem conclusionSort : Every liftScope.env (conclusion 13) (.univ 1) :=
  checkOpen (σ:=liftScope) (by unfold valid; decide +kernel)
theorem conclusionBeta : Conv (rawLift 13) (conclusion 13) :=
  ((conversion _ _ 80).get (by decide +kernel)).down
theorem liftOK : Every liftScope.env (lifts 13) (conclusion 13) :=
  rawLiftReady.conv conclusionSort conclusionBeta
end Variables

end RSTT.FlatParameters.Derivation.MarkedRows
