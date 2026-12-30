import FlatParameters.MarkedRead

/-! Pull the two marked sections over a line to the triangle along
its first coordinate. The compatibility paths are restricted too. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow familyMap atEach glueAt)
open GluingHorn (mapTo)
open GlueLift (whole pullBack mapType decoration)
set_option maxRecDepth 36000
set_option maxHeartbeats 8500000

def onSlots (t u w r f h q v z : Form) :=
  allSlots t w (mapTo t f u) (mapTo t h u) (mapTo t v u) r (mapTo t q u) z
def onLine (i b m f h q v : Form) :=
  arr (app q b) (Form.sum (alongFiber i f h (pullBack i v)) fun k =>
    Form.prod (two m f (pullBack i k)) (agreement i q (GlueLift.slots i v) k))
def pullType := param all fun i b t u w m r => arr (relabel i t u w m r)
  (all (arrow i) fun q => families i q all fun f _ h v =>
    arr (onLine i b m f h q v) (onSlots t u w r f h q v (app q b)))
def transferEach (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun i => bind (U 0) fun t => bind (arr t i) fun u =>
  bind (arrow t) fun w => bind (predicate t) fun r =>
  bind (arrow i) fun f => bind (arrow i) fun g => bind (familyMap i f g) fun h =>
  bind (rows i g) fun y => bind (arrow i) fun q =>
  bind (slots i f h y q) fun z => bind (alongFiber i f h y) fun p =>
  bind (rematch t u w r f (source i p)) fun d =>
  bind (agreement i q z p) (body i t u w r f g h y q z p d)
def moveSlots (t u w r f h y q z : Form) :=
  compatible t w (mapTo t f u) (mapTo t h u) (mapTo t y u) r (mapTo t q u) (mapTo t z u)
def slotRule := transferEach all fun _ t u w r f _ h y q z _ _ _ =>
  moveSlots t u w r f h y q z
def transferSlot := transferEach lam fun i t u w r f _ h y q z p d e =>
  let l := rematch t u w r f (source i p)
  let c := all t fun j => all (app q (app u j)) fun a => eq (two z (app u j) a) (app p (app u j))
  pair (moveSlots t u w r f h y q z) (mapTo t p u)
    (pair (Form.prod l c) d (mapTo t e u))
def pullStep := lam slotRule fun make => param lam fun i b t u w m r => lam (relabel i t u w m r) fun read =>
  lam (arrow i) fun q => families i q lam fun f g h v =>
    lam (onLine i b m f h q v) fun l => lam (app q b) fun o =>
      let k := app l o
      let a := six make i t u w r f
      let p := six a g h (pullBack i v) q (GlueLift.slots i v) (fst k)
      two p (three read f (pullBack i (fst k)) (fst (snd k))) (snd (snd k))
theorem slotChecked : Every .empty (transferSlot 0) (slotRule 0) :=
  validate (by unfold accepts; decide +kernel)

def validOpen (σ : Scope) (x y : Expr) := (check (colimits 100) σ (embed x) y).isSome
theorem checkedOpen {σ : Scope} {x y : Expr} (h : validOpen σ x y) :
    Every σ.env x y := by
  have p := ((check (colimits 100) σ (embed x) y).get h).down
  rw [raw_embed] at p
  exact p

namespace Pull
def make := free 0
def s1 := Scope.empty.bind (slotRule 0)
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
def read := free 8
def s9 := s8.bind (relabel i t u w m r 8)
def q := free 9
def s10 := s9.bind (arrow i 9)
def f := free 10
def s11 := s10.bind (arrow i 10)
def g := free 11
def s12 := s11.bind (arrow i 11)
def h := free 12
def s13 := s12.bind (familyMap i f g 12)
def v := free 13
def s14 := s13.bind (whole i f g h q 13)
def l := free 14
def s15 := s14.bind (onLine i b m f h q v 14)
def o := free 15
def s16 := s15.bind (app q b 15)

def preGoal := rematch t u w r f (source i (fst (app l o)))
def postGoal := agreement i q (GlueLift.slots i v) (fst (app l o))
def atPoint := moveSlots t u w r f h (pullBack i v) q (GlueLift.slots i v)
def head := six (six make i t u w r f) g h (pullBack i v) q (GlueLift.slots i v) (fst (app l o))
def h₁ := three read f (pullBack i (fst (app l o))) (fst (snd (app l o)))
def h₂ := snd (snd (app l o))
theorem arg0 : Every s16.env (make 16) (slotRule 16) :=
  checkedOpen (σ:=s16) (by unfold validOpen; decide +kernel)
theorem arg1 : Every s16.env (i 16) (U 0 16) :=
  checkedOpen (σ:=s16) (by unfold validOpen; decide +kernel)
theorem arg2 : Every s16.env (t 16) (U 0 16) :=
  checkedOpen (σ:=s16) (by unfold validOpen; decide +kernel)
theorem arg3 : Every s16.env (u 16) (arr t i 16) :=
  checkedOpen (σ:=s16) (by unfold validOpen; decide +kernel)
theorem arg4 : Every s16.env (w 16) (arrow t 16) :=
  checkedOpen (σ:=s16) (by unfold validOpen; decide +kernel)
theorem arg5 : Every s16.env (r 16) (predicate t 16) :=
  checkedOpen (σ:=s16) (by unfold validOpen; decide +kernel)
theorem arg6 : Every s16.env (f 16) (arrow i 16) :=
  checkedOpen (σ:=s16) (by unfold validOpen; decide +kernel)
theorem arg7 : Every s16.env (g 16) (arrow i 16) :=
  checkedOpen (σ:=s16) (by unfold validOpen; decide +kernel)
theorem arg8 : Every s16.env (h 16) (familyMap i f g 16) :=
  checkedOpen (σ:=s16) (by unfold validOpen; decide +kernel)
theorem arg9 : Every s16.env (pullBack i v 16) (rows i g 16) :=
  checkedOpen (σ:=s16) (by unfold validOpen; decide +kernel)
theorem arg10 : Every s16.env (q 16) (arrow i 16) :=
  checkedOpen (σ:=s16) (by unfold validOpen; decide +kernel)
theorem arg11 : Every s16.env (GlueLift.slots i v 16) (slots i f h (pullBack i v) q 16) :=
  checkedOpen (σ:=s16) (by unfold validOpen; decide +kernel)
theorem arg12 : Every s16.env (fst (app l o) 16) (alongFiber i f h (pullBack i v) 16) :=
  checkedOpen (σ:=s16) (by unfold validOpen; decide +kernel)
def arguments (fi hi yi qi zi pi : Form) :=
  arr (rematch t u w r fi (source i pi)) (arr (agreement i qi zi pi) (moveSlots t u w r fi hi yi qi zi))
def withSlots (fi hi yi : Form) :=
  all (arrow i) fun qi => all (slots i fi hi yi qi) fun zi =>
  all (alongFiber i fi hi yi) (arguments fi hi yi qi zi)
def withMaps (wi ri fi : Form) :=
  all (arrow i) fun gi => all (familyMap i fi gi) fun hi =>
  all (rows i gi) fun yi => all (arrow i) fun qi => all (slots i fi hi yi qi) fun zi =>
  all (alongFiber i fi hi yi) fun pi =>
    arr (rematch t u wi ri fi (source i pi)) (arr (agreement i qi zi pi) (moveSlots t u wi ri fi hi yi qi zi))
def prefixType := all (arrow t) fun wi => all (predicate t) fun ri => all (arrow i) (withMaps wi ri)
theorem step3 : Every s16.env (three make i t u 16) (prefixType 16) :=
  ((arg0.app arg1).app arg2).app arg3
theorem step6 : Every s16.env (six make i t u w r f 16) (withMaps w r f 16) :=
  ((step3.app arg4).app arg5).app arg6
theorem step9 : Every s16.env (three (six make i t u w r f) g h (pullBack i v) 16)
    (withSlots f h (pullBack i v) 16) :=
  ((step6.app arg7).app arg8).app arg9
theorem headReady : Every s16.env (head 16) (arr preGoal (arr postGoal atPoint) 16) :=
  ((step9.app arg10).app arg11).app arg12
theorem oneReady : Every s16.env (h₁ 16) (preGoal 16) :=
  checkedOpen (σ:=s16) (by unfold validOpen; decide +kernel)
theorem twoReady : Every s16.env (h₂ 16) (postGoal 16) :=
  checkedOpen (σ:=s16) (by unfold validOpen; decide +kernel)
def goal := compatible t w (mapTo t f u) (mapTo t h u) (pullBack t (mapTo t v u))
  r (mapTo t q u) (GlueLift.slots t (mapTo t v u))
theorem insert {Γ : Env} {a x y z : Expr} (h : Every (Γ.bind a) x y) (e : Every Γ z a) :
    Every Γ (Expr.subst 0 z x) (Expr.subst 0 z y) := by
  intro n Δ r
  rw [shift_subst, shift_subst]
  exact (h (r.snoc a)).inst (e r)
def recordType := whole t (mapTo t f u) (mapTo t g u) (mapTo t h u) (mapTo t q u)
def s17 := s16.bind (recordType 16)
def temporary := compatible t w (mapTo t f u) (mapTo t h u) (pullBack t (free 16))
  r (mapTo t q u) (GlueLift.slots t (free 16))
theorem tempSort : Every s17.env (temporary 17) (.univ 0) :=
  checkedOpen (σ:=s17) (by unfold validOpen; decide +kernel)
theorem recordTyped : Every s16.env (mapTo t v u 16) (recordType 16) :=
  checkedOpen (σ:=s16) (by unfold validOpen; decide +kernel)
theorem goalReady : Every s16.env (goal 16) (.univ 0) := insert tempSort recordTyped
theorem doneReady : Every s16.env (two head h₁ h₂ 16) (goal 16) := by
  have h : Every s16.env (two head h₁ h₂ 16) (atPoint 16) := (headReady.app oneReady).app twoReady
  exact h.conv goalReady ((conversion _ _ 70).get (by decide +kernel)).down
theorem pullStepChecked : Every .empty (pullStep 0) (arr slotRule pullType 0) :=
  (.lam (checkedOpen (σ:=Scope.empty) (x:=slotRule 0) (y:=.univ 1) (by unfold validOpen; decide +kernel))
    (.lam (checkedOpen (σ:=s1) (x:=U 0 1) (y:=.univ 1) (by unfold validOpen; decide +kernel))
      (.lam (checkedOpen (σ:=s2) (x:=i 2) (y:=.univ 0) (by unfold validOpen; decide +kernel))
        (.lam (checkedOpen (σ:=s3) (x:=U 0 3) (y:=.univ 1) (by unfold validOpen; decide +kernel))
          (.lam (checkedOpen (σ:=s4) (x:=arr t i 4) (y:=.univ 0) (by unfold validOpen; decide +kernel))
            (.lam (checkedOpen (σ:=s5) (x:=arrow t 5) (y:=.univ 1) (by unfold validOpen; decide +kernel))
              (.lam (checkedOpen (σ:=s6) (x:=mapType i 6) (y:=.univ 1) (by unfold validOpen; decide +kernel))
                (.lam (checkedOpen (σ:=s7) (x:=predicate t 7) (y:=.univ 1) (by unfold validOpen; decide +kernel))
                  (.lam (checkedOpen (σ:=s8) (x:=relabel i t u w m r 8) (y:=.univ 1) (by unfold validOpen; decide +kernel))
                    (.lam (checkedOpen (σ:=s9) (x:=arrow i 9) (y:=.univ 1) (by unfold validOpen; decide +kernel))
                      (.lam (checkedOpen (σ:=s10) (x:=arrow i 10) (y:=.univ 1) (by unfold validOpen; decide +kernel))
                        (.lam (checkedOpen (σ:=s11) (x:=arrow i 11) (y:=.univ 1) (by unfold validOpen; decide +kernel))
                          (.lam (checkedOpen (σ:=s12) (x:=familyMap i f g 12) (y:=.univ 0) (by unfold validOpen; decide +kernel))
                            (.lam (checkedOpen (σ:=s13) (x:=whole i f g h q 13) (y:=.univ 0) (by unfold validOpen; decide +kernel))
                              (.lam (checkedOpen (σ:=s14) (x:=onLine i b m f h q v 14) (y:=.univ 0) (by unfold validOpen; decide +kernel))
                                (.lam (checkedOpen (σ:=s15) (x:=app q b 15) (y:=.univ 0) (by unfold validOpen; decide +kernel))
                                  doneReady))))))))))))))))
end Pull

def pullBody := app pullStep transferSlot
theorem pullChecked : Every .empty (pullBody 0) (pullType 0) := Pull.pullStepChecked.app slotChecked

end RSTT.FlatParameters.Derivation.MarkedRows
