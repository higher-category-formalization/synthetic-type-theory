import FlatParameters.TrianglePromotion

/-! Expand the intrinsic restriction all the way to the fixed-side map.
The example keeps the type of the base in an arbitrary universe. -/

open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open TT.Form TT.Induction Disjunction Horn Promotion Promotion.Geometry Promotion.Triangular
set_option maxRecDepth 32000
set_option maxHeartbeats 6500000

namespace TriangleExamples

example (Γ : Env) (n : Nat) :
    Judges Γ (Triangular.bindInputs n overTriangle)
      (atTriangles n (intrinsic (familyOn Squares.A F) 6)) :=
  Triangular.fixedEdge Γ n

def expanded (d q c : Form) :=
  let s := TT.dsections (base I lo low d)
  let g := TT.dsections (Triangular.across I same d)
  let t := all I fun i => all I fun j => all (le j i) (three d i j)
  let k := lam s fun f => app (fst c) (app f lo)
  let l := lam g fun f => app f lo
  let b := edges s g k l
  let r := lam t fun z => record s g k l (TT.side z) (TT.diag z) (app (snd c) (two z lo lo))
  all s fun y => arr (app q y)
    (isEquiv (FixedHorn.source b t r y) (FixedHorn.target b y) (FixedHorn.rho b t r y))

def left (d q c : Form) := app (predicateAt probes I lo meet low same uniq d q) c

theorem reduced : Conv (left (free 0) (free 1) (free 2) 3)
    (expanded (free 0) (free 1) (free 2) 3) :=
  ((conversion _ _ 140).get (by decide +kernel)).down

def witness := marked lo meet low same uniq D
def assignment := Transpose.add (Transpose.add (Transpose.add (fun _ => Expr.univ 0) (D 1))
  (localSide D 1)) (witness 1)

example : Conv (intrinsic D 1) (expanded D (localSide D) witness 1) := by
  have e : Conv (left D (localSide D) witness 1) (expanded D (localSide D) witness 1) :=
    reduced.subst assignment
  exact Conv.trans (y:=condition D 1) .beta (.trans (.two (.refl _) pointAt.symm) e)

end TriangleExamples
