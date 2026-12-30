import FlatParameters.VertexDetection
import FlatParameters.PromotionRemaining

namespace RSTT.FlatParameters.Derivation.Promotion.Squares.Testing
open TT TT.Form TT.Induction Disjunction Horn Geometry Computation
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

inductive Face where
| whole | bottomFirst | bottomSecond | rightFirst | rightSecond

def projected (f : Face) (d : Form) := match f with
| .whole => d
| .bottomFirst => Vertices.projection true I (Vertices.west I lo d)
| .bottomSecond => Vertices.projection false I (Vertices.west I lo d)
| .rightFirst => Vertices.projection true I (Vertices.north I hi d)
| .rightSecond => Vertices.projection false I (Vertices.north I hi d)

def probe (f : Face) := lam TT.simplex fun z =>
  let a := fst z
  let b := fst (snd z)
  match f with
  | .whole => two Q a b
  | .bottomFirst => two Q a lo
  | .bottomSecond => two Q b lo
  | .rightFirst => two Q hi a
  | .rightSecond => two Q hi b

def actual (f : Face) := TT.innerAt (projected f Y) 6
def computed (f : Face) := Expr.two .app Triangle.hornTest (after Triangle.shape (A 6) (probe f 6))
def witness (f : Face) := app V (probe f) 6

theorem target (f : Face) (Γ : Env) :
    Judges (Γ.bind Input.d) (TT.innerAt (projected f (free 0)) 1) (.univ 0) := by
  cases f <;> exact ofOld (g:=[Input.d]) (TT.checked 110 (by decide +kernel)) (Extends.empty.bind _)
theorem probeBeta (f : Face) : Conv (computed f) (actual f) := by
  cases f <;> exact ((conversion _ _ 75).get (by decide +kernel)).down

variable (Γ : Env) (n : Nat)
theorem targetTyped (f : Face) : Judges (context Γ n) (actual f) (.univ 0) := by
  have t := (target f (context Γ n)).inst (yTyped Γ n)
  cases f <;> exact t

theorem inputTyped (f : Face) :
    Judges (context Γ n) (probe f 6) (Triangle.shape.fn (X 6)) := by
  have t := Judges.here (Γ:=context Γ n) (a:=Triangle.shape)
  have p := (atPlane Γ n).wk Triangle.shape
  apply Judges.lam (Triangle.shapeTyped _)
  cases f with
  | whole => exact (p.app t.fst).app t.snd.fst
  | bottomFirst => exact (p.app t.fst).app (.basic .lo)
  | bottomSecond => exact (p.app t.snd.fst).app (.basic .lo)
  | rightFirst => exact (p.app (.basic .hi)).app t.fst
  | rightSecond => exact (p.app (.basic .hi)).app t.snd.fst

theorem witnessTyped (f : Face) : Judges (context Γ n) (witness f) (actual f) := by
  have u : Judges (context Γ n) (witness f) (computed f) :=
    (atInner Γ n).app (inputTyped Γ n f)
  exact u.conv (targetTyped Γ n f) (probeBeta f)

end RSTT.FlatParameters.Derivation.Promotion.Squares.Testing
