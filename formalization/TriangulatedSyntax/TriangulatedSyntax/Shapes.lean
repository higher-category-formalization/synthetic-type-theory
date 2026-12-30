import TriangulatedSyntax.Transpose
/-! The walking isomorphism uses two triangles with a common edge.
Their two long edges are contracted by separate homotopy pushouts. -/
namespace RSTT.TT
open Form
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

def disj (a b : Form) := unary .trunc (binary .sum a b)
def simplex := sum I fun i => sum I fun j => le j i
def triangleAt (i j h : Form) := pair simplex i (pair (sum I fun t => le t i) j h)
def edge01 := lam I fun i => triangleAt i lo (app (constant .botLe) i)
def edge12 := lam I fun j => triangleAt hi j (app (constant .leTop) j)
def diagonal := lam I fun i => triangleAt i i (app (constant .leSelf) i)

def inner (t : Form) := disj (eq (fst t) hi) (eq (fst (snd t)) lo)
def horn := sum simplex inner
def incl := lam horn fst

def po := binary .pushout
def inl := binary .left
def inr := binary .right
def collapse := lam I fun _ => constant .star
def longL := compose I (inl edge01 edge12) diagonal
def longR := compose I (inr edge01 edge12) diagonal
def longR' := compose I (inl longL collapse) longR
def walking := po longR' collapse

def localAt (x a : Form) := isEquiv a (arr x a) (lam a fun y => lam x fun _ => y)
def simplicial (a : Form) :=
  all I fun i => all I fun j => localAt (disj (le i j) (le j i)) a
def rezk (a : Form) := localAt walking a
def restrictAt (x y k a : Form) :=
  isEquiv (arr y a) (arr x a) (lam (arr y a) fun f => compose x f k)
def segal (a : Form) := restrictAt horn simplex incl a
def category (a : Form) := prod (simplicial a) (prod (segal a) (rezk a))

theorem horns : Has [] (incl 0) (arr horn simplex 0) := checked 64 rfl
theorem walking_typed : Has [] (walking 0) (.univ 0) := checked 96 rfl
theorem category_typed : Has [] (lam (U 0) category 0) (arr (U 0) (U 0) 0) :=
  checked 130 rfl
end RSTT.TT
