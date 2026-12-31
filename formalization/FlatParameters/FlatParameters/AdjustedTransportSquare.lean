import FlatParameters.AdjustedTransportFiber

/-! Pull the square comparison back to the reparameterized square in the triangle. -/
namespace RSTT.FlatParameters.Derivation.AdjustedTransport.Normal
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (arrow product)
open Triangle39 (base point)
open Triangle (shape shapeTyped)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

def wedge : Form := fun n => Triangle39.wedge (T n)
def square := lam I fun i => lam I fun j => pair (product X TT.simplex) Z (two wedge i j)

theorem squareTyped : Judges context (square 6) (baseAt 6).power.power := by
  have y : Judges context (wedge 6) shape.power.power := Triangle39.wedgeTyped ht
  have v : Judges ((context.bind (I 0)).bind (I 0)) (wedge 8) shape.power.power :=
    (y.wkFn (I 0)).wkFn (I 0)
  have u : Judges (context.bind (I 0)) (.var 0) (I 0) := .here
  have q := (v.applyFn (u.wk (I 0))).applyFn (Judges.here (Γ:=context.bind (I 0)) (a:=I 0))
  have b := Triangle39.pointTyped ((hx.wk (I 0)).wk (I 0)) ((hz.wk (I 0)).wk (I 0)) q
  exact .lam (.basic .interval) (.lam (.basic .interval) b)

def law := Path.law I lo hi family action r seg
theorem lawTyped : Judges context (law 6) (.univ 0) :=
  (Open.lawTyped .empty).replace assigned

theorem formula : Conv (SquareTransport.formula (A 6) (W 6) (square 6)) (law 6) :=
  ((conversion _ _ 60).get (by decide +kernel)).down

theorem comparisonOnSquare : ∃ p, Judges context p (law 6) := by
  obtain ⟨_,p⟩ := SquareTransport.fromFour (Triangle39.baseTyped hx) ha hw squareTyped hfour
  exact ⟨_,p.conv lawTyped formula⟩

def diag := eq (app r T) (Path.long I r seg)
def edge := eq (two r T hi) (two r hi hi)
def value := Path.conclusion I lo hi TT.simplex family action r seg T low hi high
theorem read : Judges context (sub input Open.term) ((law 6).fn (value 6)) :=
  (Open.typed .empty).replace assigned

theorem segTyped : Judges context (seg 6) (arr I I 6) :=
  .lam (.basic .interval) (((Judges.basic .join).applyFn (ht.wk (I 0))).applyFn .here)
theorem longTyped : Judges context (Path.long I r seg 6) shape.power := by
  have k : Judges context (seg 6) (Triangle.I.fn Triangle.I) := segTyped
  have i : Judges (context.bind (I 0)) (.var 0) (I 0) := .here
  have d : Judges (context.bind (I 0)) (r 7) (Triangle.I.fn shape.power) := Open.rTyped _
  exact .lam (.basic .interval) ((d.applyFn ((k.wkFn (I 0)).applyFn i)).applyFn i)
theorem diagonalTyped : Judges context (diag 6) (.univ 0) :=
  .ident (shapeTyped context).power ((Open.rTyped _).app ht) longTyped

theorem convertDiagonal :
    Conv (.two .ident (Triangle39.straight (T 6)) (SquareTransport.along (wedge 6))) (diag 6) :=
  ((conversion _ _ 60).get (by decide +kernel)).down
theorem diagonal : ∃ p, Judges context p (diag 6) := by
  obtain ⟨_,p⟩ := Triangle39.overDiagonal ht
  exact ⟨_,p.conv diagonalTyped convertDiagonal⟩

theorem topTyped : Judges context (top 6) (edge 6) := by
  have d : Judges context (r 6) (Triangle.I.fn shape.power) := Open.rTyped _
  have h : Judges context (hi 6) (I 6) := .basic .hi
  have a := (d.applyFn ht).applyFn h
  have b := (d.applyFn h).applyFn h
  exact (Triangle39.topWitnessTyped ht).conv (.ident (shapeTyped _) a b)
    (.two (.symm (.trans (.two .beta (.refl _)) .beta))
      (.symm (.trans (.two .beta (.refl _)) .beta)))

theorem reached : ∃ p, Judges context p (target 6) := by
  obtain ⟨_,p⟩ := comparisonOnSquare
  obtain ⟨_,q⟩ := diagonal
  exact ⟨_,((read.applyFn p).app q).app topTyped⟩

end RSTT.FlatParameters.Derivation.AdjustedTransport.Normal
