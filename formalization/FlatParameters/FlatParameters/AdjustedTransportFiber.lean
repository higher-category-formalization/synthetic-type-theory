import FlatParameters.AdjustedTransportNormal
import FlatParameters.AdjustedTransportBoundary
import FlatParameters.Triangle39Shift

/-! Lift along a triangular line, with the parameter in X held fixed. -/
namespace RSTT.FlatParameters.Derivation.AdjustedTransport.Normal
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (arrow product)
open Triangle39 (base point pointTyped branch branchTyped)
open Triangle (shape shapeTyped)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

def baseAt (n : Nat) := base (X n)
def familyAt (n : Nat) := (baseAt n).fn (.univ 0)
def choicesAt (n : Nat) := Categories.coherent (baseAt n) (A n)
def first := Env.empty.bind (U 1 0)
def second := first.bind (familyAt 1)
def third := second.bind (choicesAt 2)
def fourth := third.bind (X 3)
def parameters := fourth.bind (I 4)
def facts := Categories.four (baseAt 5) (A 5)
def context := parameters.bind facts

theorem hx : Judges context (X 6) (.univ 1) :=
  (((((Judges.here (Γ:=.empty) (a:=U 1 0)).wk (familyAt 1)).wk
    (choicesAt 2)).wk (X 3)).wk (I 4)).wk facts
theorem ha : Judges context (A 6) (familyAt 6) :=
  ((((Judges.here (Γ:=first) (a:=familyAt 1)).wk (choicesAt 2)).wk (X 3)).wk (I 4)).wk facts
theorem hw : Judges context (W 6) (choicesAt 6) :=
  (((Judges.here (Γ:=second) (a:=choicesAt 2)).wk (X 3)).wk (I 4)).wk facts
theorem hz : Judges context (Z 6) (X 6) :=
  ((Judges.here (Γ:=third) (a:=X 3)).wk (I 4)).wk facts
theorem ht : Judges context (T 6) (I 6) :=
  (Judges.here (Γ:=fourth) (a:=I 4)).wk facts
theorem hfour : Judges context (.var 0) (Categories.four (baseAt 6) (A 6)) := .here
theorem familyTyped : Judges context (family 6) (shape.fn (.univ 0)) :=
  Triangle39.branchTyped hx ha hz

def path := arr I TT.simplex
def l := free 6
def atLine := context.bind (path 6)
def atSource := app family (app l lo)
def atNode := atLine.bind (atSource 7)
def start := free 7
theorem lineTyped : Judges atNode (line l 8) (baseAt 8).power := by
  have y : Judges atNode (l 8) shape.power :=
    (Judges.here (Γ:=context) (a:=path 6)).wk (atSource 7)
  have x : Judges atNode (X 8) (.univ 1) := (hx.wk (path 6)).wk (atSource 7)
  have z : Judges atNode (Z 8) (X 8) := (hz.wk (path 6)).wk (atSource 7)
  exact .lam (.basic .interval) (Triangle39.pointTyped (x.wk (I 0)) (z.wk (I 0)) ((y.wkFn (I 0)).applyFn .here))

def endAt (i : Form) := app A (app (line l) i)
def atHeight (i : Form) := app family (app l i)
theorem compute (i : Form) : Conv (atHeight i 8) (endAt i 8) := by
  refine .trans .beta (.two (.refl _) (.symm .beta))
theorem actionTyped : Judges context (action 6) (Open.M family 6) := by
  have y : Judges atLine (l 7) shape.power := .here
  have a : Judges atNode (A 8) (familyAt 8) := (ha.wk (path 6)).wk (atSource 7)
  have w : Judges atNode (W 8) (choicesAt 8) := (hw.wk (path 6)).wk (atSource 7)
  have d : Judges atLine (atSource 7) (.univ 0) :=
    (familyTyped.wkFn (path 6)).applyFn (y.applyFn (.basic .lo))
  have z : Judges atNode (start 8) (atHeight lo 8) := .here
  have u := z.conv (a.applyFn (lineTyped.applyFn (.basic .lo))) (compute lo)
  have b : Judges atNode (atHeight hi 8) (.univ 0) :=
    ((familyTyped.wkFn (path 6)).wkFn (atSource 7)).applyFn ((y.wkFn (atSource 7)).applyFn (.basic .hi))
  exact .lam (shapeTyped _).power (.lam d
    ((SquareTransport.endpointTyped a w lineTyped u).conv b (compute hi).symm))

def input := Transpose.add (Transpose.add (Transpose.add (fun _ => .univ 0)
  (family 6)) (action 6)) (T 6)
theorem assigned : SubOK (Open.stage .empty) context input := by
  unfold Open.stage input
  refine @Transpose.extend _ _ _ _ .plain _ ?_ ht
  refine @Transpose.extend _ _ _ _ .plain _ ?_ actionTyped
  refine @Transpose.extend _ _ _ _ .plain _ ?_ familyTyped
  intro i t ρ h
  cases h.1

end RSTT.FlatParameters.Derivation.AdjustedTransport.Normal
