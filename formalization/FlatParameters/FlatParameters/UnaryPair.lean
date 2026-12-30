import FlatParameters.UnarySorted

/-! Read the comparison lift as a single disjunction of two
pointwise inequalities, uniform over the entire square. -/
namespace RSTT.FlatParameters.Probes.Comparison
open TT TT.Form TT.Induction Derivation Derivation.Disjunction Derivation.Horn
  Derivation.GluingHorn
set_option maxRecDepth 27000
set_option maxHeartbeats 5200000

def square (a t : Form) := arr a (arr a t)
def mapSquare (a t f : Form) := lam (square a t) fun h =>
  lam a fun x => app (lam (arr a t) fun u => lam a fun y => app f (app u y)) (app h x)
def sheaf (a _b r q : Form) := all a fun x => all a fun y => app r (two q x y)
def faces (a b r s q : Form) := either (sheaf a b r q) (sheaf a b s q)
def jointData (a _b x y _v f g _k _q z : Form) :=
  let d := fst z
  either (Form.fiber (square a x) (mapSquare a x f) d)
    (Form.fiber (square a y) (mapSquare a y g) d)

def readRule := all (U 0) fun a => all (U 0) fun b =>
  all (U 0) fun x => all (U 0) fun y => all (U 0) fun v =>
  all (arr x v) fun f => all (arr y v) fun g => all (arr v b) fun k =>
  all (arr b (U 0)) fun r => all (arr b (U 0)) fun s =>
  arr (all x fun t => app r (app k (app f t))) (arr (all y fun t => app s (app k (app g t)))
  (all (square a b) fun q =>
    all (Form.fiber (square a v) (mapSquare a v k) q) fun z =>
      arr (jointData a b x y v f g k q z) (faces a b r s q)))

def readAt (a b x v f k r l q z : Form) :=
  let front := mapSquare a v k
  let toFace := mapSquare a x f
  let test := lam (square a b) (sheaf a b r)
  lam (Form.fiber (square a x) toFace (fst z)) fun w =>
    let p := lam a fun i => lam a fun j => app l (two (fst w) i j)
    let e := app front (app toFace (fst w))
    let t := carry 0 (square a b) test e p (app front (fst z)) (ap front (snd w))
    carry 0 (square a b) test (app front (fst z)) t q (snd z)

def readTerm := lam moveEither fun move =>
  lam (U 0) fun a => lam (U 0) fun b =>
  lam (U 0) fun x => lam (U 0) fun y => lam (U 0) fun v =>
  lam (arr x v) fun f => lam (arr y v) fun g => lam (arr v b) fun k =>
  lam (arr b (U 0)) fun r => lam (arr b (U 0)) fun s =>
  lam (all x fun t => app r (app k (app f t))) fun l =>
  lam (all y fun t => app s (app k (app g t))) fun h =>
  lam (square a b) fun q =>
  lam (Form.fiber (square a v) (mapSquare a v k) q) fun z =>
    let u := Form.fiber (square a x) (mapSquare a x f) (fst z)
    let w := Form.fiber (square a y) (mapSquare a y g) (fst z)
    six move u w (sheaf a b r q) (sheaf a b s q)
      (readAt a b x v f k r l q z) (readAt a b y v g k s h q z)

def leF (a m : Form) := lam (pairs a) (leAt m)
def geF (a m : Form) := lam (pairs a) (geAt m)
def readings := all (introType 0) fun i => all (U 0) fun a => all (op a) fun m =>
  let f := three (testMap incL) i a m
  let g := three (testMap incR) i a m
  let v := domain a m
  all (square a (pairs a)) fun q =>
  all (Form.fiber (square a v) (mapSquare a v (projectionF a m)) q) fun z =>
    arr (jointData a (pairs a) (left a m) (right a m) v f g (projectionF a m) q z)
      (faces a (pairs a) (leF a m) (geF a m) q)

def applyRead := lam readRule fun read => lam (introType 0) fun i =>
  lam (U 0) fun a => lam (op a) fun m =>
    let f := three (testMap incL) i a m
    let g := three (testMap incR) i a m
    let h := six read a (pairs a) (left a m) (right a m) (domain a m) f
    six h g (projectionF a m) (leF a m) (geF a m)
      (lam (left a m) snd) (lam (right a m) snd)

theorem readChecked : Every .empty (readTerm 0) (arr moveEither readRule 0) :=
  validate (by unfold accepts; decide +kernel)
theorem applyChecked : Every .empty (applyRead 0) (arr readRule readings 0) :=
  validate (by unfold accepts; decide +kernel)

def readOp := applyToInterval (.two .app (applyRead 0) (.two .app (readTerm 0) moveOp))
def pairFaces (q : Expr) := Expr.subst 0 q
  (faces I (pairs I) (leF I meet) (geF I meet) (free 0) 1)

open Transpose
def lifted (q : Expr) := FlatParameters.fiber (cubes 2 V) (act 2 V π) q
def supplied := uniform 2 (.one .fst (.var 0))

theorem typed (Γ : Env) :
    Judges Γ readOp (.bind .pi (cubes 2 B) (.bind .pi (lifted (.var 0))
      (supplied.fn ((faces I (pairs I) (leF I meet) (geF I meet) (free 0) 1).wk 0)))) := by
  have h : Judges Γ (readTerm 0) (arr moveEither readRule 0) := readChecked.closed 0 Γ
  have k : Judges Γ (applyRead 0) (arr readRule readings 0) := applyChecked.closed 0 Γ
  have t := (k.app (h.app (moveTyped Γ))).app (introTyped Γ 0)
  exact (t.app (.basic .interval)).app (.basic .meet)

theorem sub_lifted (s : Sub) (q : Expr) :
    sub s (lifted q) = lifted (sub s q) := by
  rw [lifted,sub_fiber,sub_cubes,sub_act,constSub _ (VTyped .empty),constSub _ (projectionTyped .empty)]
  rfl

theorem sub_uniform (s : Sub) (z : Expr) :
    sub s (uniform 2 z) = uniform 2 (sub s z) := by
  have u := constSub s (jLTyped .empty)
  have v := constSub s (jRTyped .empty)
  simp only [uniform,branch,disjoin,sub,sub_fiber,sub_cubes,sub_act,
    constSub _ (XTyped .empty),constSub _ (YTyped .empty),u,v]

theorem pairFacesTyped {Γ : Env} {q z w : Expr} (hq : Judges Γ q (cubes 2 B))
    (hz : Judges Γ z (lifted q)) (hw : Judges Γ w (uniform 2 (.one .fst z))) :
    Judges Γ (.two .app (evaluate readOp q z) w) (pairFaces q) := by
  have u := (typed Γ).app hq
  rw [← sub_replace,sub,sub_lifted,sub_fn,supplied,sub_uniform,sub_wk] at u
  have t := u.app hz
  rw [← sub_replace,sub_fn,sub_uniform,sub_replace (Expr.wk 0 _),Expr.sub_wk] at t
  exact t.applyFn hw

end RSTT.FlatParameters.Probes.Comparison
