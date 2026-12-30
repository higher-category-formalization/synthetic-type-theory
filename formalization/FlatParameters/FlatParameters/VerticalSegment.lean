import FlatParameters.VerticalStationary
import FlatParameters.VerticalExt

/-! Restriction to the segment at a given point of the base. -/
namespace RSTT.FlatParameters.Derivation.VerticalTransport
open TT TT.Form TT.Induction Disjunction
open GlueLift (atLines markMap mapType select pullBack)
open RelativeGluing (atEach graph product family glued)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000


def segment (i x w : Form) := lam i fun j => pair (product x i) w j
def target (i x g : Form) := lam (product x i) fun z => app g (fst z)
def projection (i b x f g h : Form) := lam (product x i) fun z =>
  lam (glued (app f (fst z)) (app g (fst z)) (app h (fst z)) (eq (snd z) b)) fst
def conditions (i b x f g h m : Form) :=
  markMap i m (product x i) (family x i b f g h) (target i x g) (projection i b x f g h)
def along (i b d x f g h w z : Form) :=
  let u := segment i x z
  two d (mapTo i (family x i b f g h) u) (app w u)

namespace Open
open MarkedRows.Variables (valid checkOpen)
def law := free 0
def i := free 1
def b := free 2
def e := free 3
def m := free 4
def s := free 5
def r := free 6
def l := free 7
def d := free 8
def stat := free 9
def x := free 10
def f := free 11
def g := free 12
def h := free 13
def a := free 14
def c := free 15
def w := free 16
def p := free 17
def z := free 18

def base := product x i
def gl := family x i b f g h
def scope :=
  ([conditions i b x f g h m 17,atLines i base l gl 16,atEach x r g 15,atEach x s g 14,
    RelativeGluing.familyMap x f g 13,arr x (U 0) 12,arr x (U 0) 11,U 1 10,
    stable i m s r 9,GlueLift.decode i b m l 8,GlueLift.pred i 7,
    arr (U 0) (U 0) 6,arr (U 0) (U 0) 5,mapType i 4,i 3,i 2,U 0 1,extType 0] :
    List Expr).foldr (fun y u => Scope.bind u y) Scope.empty
def point := scope.bind (x 18)
def A := app f z
def C := app g z
def H := app h z
def u := segment i x z
def D := line i b A C H
def choice := GlueLift.select i b D (app m D)
def keep := kept i b A C H m D
def selectLine := along i b d x f g h w z
def station := three stat C (app a z) (app c z)
def prepared := four (four law i b e m) A C H station
def result := all choice fun t => arr keep (compare b e A C H t)
theorem prepare : Every point.env (prepared 19) (result 19) :=
  checkOpen (σ:=point) (by unfold valid; decide +kernel)
end Open
end RSTT.FlatParameters.Derivation.VerticalTransport
