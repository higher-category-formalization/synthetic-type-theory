import TriangulatedSyntax.Check

/-! Transpose a family by taking a homotopy fiber over the unit.
Unlike a transpose on bare predicates this keeps the witnesses. -/
namespace RSTT.TT
open Form
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- For closed A, B and f : Bᴵ → A take the center of the fiber of
the action of the counit at mod♭ f. -/
def center (a b f : Form) := fst (app (binary .tiny a b) (box f))
def mate (a b f : Form) := extract (fst (center a b f))
def triangle (a b f : Form) := snd (center a b f)
def unitAt (x : Form) := mate (pow x) x (lam (pow x) id)
def rightMap (e a q : Form) := mate a (reprT e) (compose (pow (reprT e)) q (eps e))

def total (a : Form) (p : Form → Form) := sum (pow a) p
def drop (a : Form) (p : Form → Form) := lam (total a p) fst

def amazing (a : Form) (p : Form → Form) (x : Form) : Form :=
  let e := total a p
  fiber (reprT e) (rightMap e (pow a) (drop a p)) (app (unitAt a) x)

def covLift (f : Form) :=
  all (app f lo) fun x => contr
    (sum (all I fun i => app f i) fun s => eq (app s lo) x)

def spaces := sum (U 0) (amazing (U 0) covLift)
def points := lam spaces fst

theorem unit_typed : Has [] (unitAt (U 0) 0) (arr (U 0) (reprT (pow (U 0))) 0) :=
  checked 50 rfl

theorem covLift_typed : Has [] (lam (pow (U 0)) covLift 0) (arr (pow (U 0)) (U 0) 0) :=
  checked 50 rfl

theorem spaces_typed : Has [] (spaces 0) (.univ 1) := checked 100 rfl
theorem points_typed : Has [] (points 0) (arr spaces (U 0) 0) := checked 100 rfl

end RSTT.TT
