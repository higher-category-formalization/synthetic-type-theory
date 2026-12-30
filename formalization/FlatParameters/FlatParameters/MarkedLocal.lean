import FlatParameters.MarkedPullSort

/-! The two directions of the matching criterion turn the assembled
diagonal test into the original predicate on an edge. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow familyMap atEach glueAt)
open GluingHorn (mapTo)
open GlueLift (whole pullBack mapType decoration zeros)
set_option maxRecDepth 43000
set_option maxHeartbeats 12000000

def markedOn (i b m f g h q v : Form) := decoration i b f h (app m f) (app m g) q v
def edgeTest (i b m s q : Form) := families i q all fun f g h v =>
  arr (atEach i s f) (arr (atEach i s g)
    (arr (markedOn i b m f g h q v) (two m (glueAt i f g h q) v)))
def matchOn (_i b t u w s r q : Form) :=
  matchRule t w (mapTo t q u) (app q b) r s
def localStep := param all fun i b t u w m r =>
  all (arr (U 0) (U 0)) fun s => all (arrow i) fun q =>
  arr (relabel i t u w m r) (arr (recognize i t u w m r)
    (arr (matchOn i b t u w s r q) (edgeTest i b m s q)))
def localBody := lam pullType fun pull =>
  param lam fun i b t u w m r =>
  lam (arr (U 0) (U 0)) fun s => lam (arrow i) fun q =>
  lam (relabel i t u w m r) fun read => lam (recognize i t u w m r) fun back =>
  lam (matchOn i b t u w s r q) fun test =>
  families i q lam fun f g h v =>
    lam (atEach i s f) fun sf => lam (atEach i s g) fun sg =>
    lam (markedOn i b m f g h q v) fun k =>
      let source := three read g (pullBack i v) (fst k)
      let j := three (six pull i b t u w m) r read q
      let fields := five j f g h v (snd k)
      let p := four test (mapTo t f u) (mapTo t g u) (mapTo t h u) (mapTo t v u)
      let e := four p (mapTo t sf u) (mapTo t sg u) source fields
      three back (glueAt i f g h q) v e

namespace LocalIn
def pull := free 0
def s1 := Scope.empty.bind (pullType 0)
def i := free 1
def s2 := s1.bind (U 0 1)
def b := free 2
def s3 := s2.bind (i 2)
def t := free 3
def s4 := s3.bind (U 0 3)
def u := free 4
def s5 := s4.bind (arr t i 4)
def w := free 5
def s6 := s5.bind (arrow t 5)
def m := free 6
def s7 := s6.bind (mapType i 6)
def r := free 7
def s8 := s7.bind (predicate t 7)
def s := free 8
def s9 := s8.bind (arr (U 0) (U 0) 8)
def q := free 9
def s10 := s9.bind (arrow i 9)
def read := free 10
def s11 := s10.bind (relabel i t u w m r 10)
def back := free 11
def s12 := s11.bind (recognize i t u w m r 11)
def test := free 12
def s13 := s12.bind (matchOn i b t u w s r q 12)
def f := free 13
def s14 := s13.bind (arrow i 13)
def g := free 14
def s15 := s14.bind (arrow i 14)
def h := free 15
def s16 := s15.bind (familyMap i f g 15)
def v := free 16
def s17 := s16.bind (whole i f g h q 16)
def sf := free 17
def s18 := s17.bind (atEach i s f 17)
def sg := free 18
def s19 := s18.bind (atEach i s g 18)
def k := free 19
def s20 := s19.bind (markedOn i b m f g h q v 19)
def ft := mapTo t f u
def gt := mapTo t g u
def ht := mapTo t h u
def vt := mapTo t v u
def qt := mapTo t q u
def source := three read g (pullBack i v) (fst k)
def j := three (six pull i b t u w m) r read q
def pre := four j f g h v
def fields := app pre (snd k)
def face := four test ft gt ht vt
def ordinary := two face (mapTo t sf u) (mapTo t sg u)
def basic := app r (base t w gt vt)
def needed := onSlots t u w r f h q v (app q b)
def target := app r (plane t w ft gt ht qt vt)
def label := two m (glueAt i f g h q) v
def supplied := onLine i b m f h q v
def result := two ordinary source fields
def expectation := rematch t u w r (glueAt i f g h q) v
def reflect := two back (glueAt i f g h q) v
theorem sourceReady : Every s20.env (source 20) (basic 20) :=
  checkedOpen (σ:=s20) (by unfold validOpen; decide +kernel)
theorem preReady : Every s20.env (pre 20) (arr supplied needed 20) :=
  checkedOpen (σ:=s20) (by unfold validOpen; decide +kernel)
theorem inputReady : Every s20.env (snd k 20) (supplied 20) :=
  checkedOpen (σ:=s20) (by unfold validOpen; decide +kernel)
theorem fieldsReady : Every s20.env (fields 20) (needed 20) := preReady.app inputReady
theorem ordinaryReady : Every s20.env (ordinary 20) (arr basic (arr needed target) 20) :=
  checkedOpen (σ:=s20) (by unfold validOpen; decide +kernel)
theorem resultReady : Every s20.env (result 20) (target 20) :=
  (ordinaryReady.app sourceReady).app fieldsReady
theorem expectedSort : Every s20.env (expectation 20) (.univ 0) :=
  checkedOpen (σ:=s20) (by unfold validOpen; decide +kernel)
theorem fromReady : Every s20.env (reflect 20) (arr expectation label 20) :=
  checkedOpen (σ:=s20) (by unfold validOpen; decide +kernel)
theorem doneReady : Every s20.env (app reflect result 20) (label 20) :=
  fromReady.app (resultReady.conv expectedSort ((conversion _ _ 65).get (by decide +kernel)).down)
theorem sort1 : Every s1.env (U 0 1) (.univ 1) :=
  checkedOpen (σ:=s1) (by unfold validOpen; decide +kernel)
theorem sort2 : Every s2.env (i 2) (.univ 0) :=
  checkedOpen (σ:=s2) (by unfold validOpen; decide +kernel)
theorem sort3 : Every s3.env (U 0 3) (.univ 1) :=
  checkedOpen (σ:=s3) (by unfold validOpen; decide +kernel)
theorem sort4 : Every s4.env (arr t i 4) (.univ 0) :=
  checkedOpen (σ:=s4) (by unfold validOpen; decide +kernel)
theorem sort5 : Every s5.env (arrow t 5) (.univ 1) :=
  checkedOpen (σ:=s5) (by unfold validOpen; decide +kernel)
theorem sort6 : Every s6.env (mapType i 6) (.univ 1) :=
  checkedOpen (σ:=s6) (by unfold validOpen; decide +kernel)
theorem sort7 : Every s7.env (predicate t 7) (.univ 1) :=
  checkedOpen (σ:=s7) (by unfold validOpen; decide +kernel)
theorem sort8 : Every s8.env (arr (U 0) (U 0) 8) (.univ 1) :=
  checkedOpen (σ:=s8) (by unfold validOpen; decide +kernel)
theorem sort9 : Every s9.env (arrow i 9) (.univ 1) :=
  checkedOpen (σ:=s9) (by unfold validOpen; decide +kernel)
theorem sort10 : Every s10.env (relabel i t u w m r 10) (.univ 1) :=
  checkedOpen (σ:=s10) (by unfold validOpen; decide +kernel)
theorem sort11 : Every s11.env (recognize i t u w m r 11) (.univ 1) :=
  checkedOpen (σ:=s11) (by unfold validOpen; decide +kernel)
theorem sort12 : Every s12.env (matchOn i b t u w s r q 12) (.univ 1) :=
  checkedOpen (σ:=s12) (by unfold validOpen; decide +kernel)
theorem sort13 : Every s13.env (arrow i 13) (.univ 1) :=
  checkedOpen (σ:=s13) (by unfold validOpen; decide +kernel)
theorem sort14 : Every s14.env (arrow i 14) (.univ 1) :=
  checkedOpen (σ:=s14) (by unfold validOpen; decide +kernel)
theorem sort15 : Every s15.env (familyMap i f g 15) (.univ 0) :=
  checkedOpen (σ:=s15) (by unfold validOpen; decide +kernel)
theorem sort16 : Every s16.env (whole i f g h q 16) (.univ 0) :=
  checkedOpen (σ:=s16) (by unfold validOpen; decide +kernel)
theorem sort17 : Every s17.env (atEach i s f 17) (.univ 0) :=
  checkedOpen (σ:=s17) (by unfold validOpen; decide +kernel)
theorem sort18 : Every s18.env (atEach i s g 18) (.univ 0) :=
  checkedOpen (σ:=s18) (by unfold validOpen; decide +kernel)
theorem sort19 : Every s19.env (markedOn i b m f g h q v 19) (.univ 0) :=
  checkedOpen (σ:=s19) (by unfold validOpen; decide +kernel)

def skip : Nat → Expr → Expr
  | n+1, .bind _ _ y => skip n y
  | _, y => y
theorem close16 : Every s16.env (skip 16 (localBody 0)) (skip 16 (arr pullType localStep 0)) :=
  sort16.lam (sort17.lam (sort18.lam (sort19.lam (doneReady))))
theorem close12 : Every s12.env (skip 12 (localBody 0)) (skip 12 (arr pullType localStep 0)) :=
  sort12.lam (sort13.lam (sort14.lam (sort15.lam (close16))))
theorem close8 : Every s8.env (skip 8 (localBody 0)) (skip 8 (arr pullType localStep 0)) :=
  sort8.lam (sort9.lam (sort10.lam (sort11.lam (close12))))
theorem close4 : Every s4.env (skip 4 (localBody 0)) (skip 4 (arr pullType localStep 0)) :=
  sort4.lam (sort5.lam (sort6.lam (sort7.lam (close8))))
theorem close0 : Every .empty (skip 0 (localBody 0)) (skip 0 (arr pullType localStep 0)) :=
  Pull.pullSort.lam (sort1.lam (sort2.lam (sort3.lam (close4))))
end LocalIn

def localOp := Expr.two .app (localBody 0) (pullBody 0)
theorem localReady : Every .empty localOp (localStep 0) := LocalIn.close0.app pullChecked

end RSTT.FlatParameters.Derivation.MarkedRows
