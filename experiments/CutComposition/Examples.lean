import FlatParameters.CutComposition

/-! A second spelling in the Script notation of CutInterval.
The input uses the very same Segment.cut and Sorting.fiber terms. -/
namespace RSTT.FlatParameters.Derivation.CutExample
open TT Script Sorting

def basic (x : Basic) : Script := fun _ => .basic x
def fromForm (x : Form) : Script := fun n => embed (x n)
def asForm (x : Script) : Form := fun n => (x n).raw
def I := basic .interval
def m := basic .meet
def b := basic .lo
def d := basic .leSelf
def v := basic .botLe
def seg (t : Script) := fromForm (TT.segal (asForm t))
def K := Sorting.fiber I m
def cuts := Segment.cut 0 I m (basic .meetAssoc) d
def f01 := fromForm TT.edge01
def f12 := fromForm TT.edge12
def diag := fromForm TT.diagonal

def inputs (t : Script) := piT I fun i => arr (K i) (app t i)
def junction (p q : Script) := piT I fun i =>
  path (bin p i (Segment.pt I m i i (app d i))) (bin q i (Segment.pt I m i b (app v i)))
def side (edge p i f : Script) := piT I fun j =>
  path (app f (app edge j)) (bin p i (bin cuts j i))
def long (i f : Script) := piT I fun j =>
  path (app f (app diag j)) (app f (app diag (bin m j i)))

def answer (t p q : Script) :=
  piT I fun i => sig (arr (fromForm TT.simplex) (app t i)) fun f =>
  Derivation.prod (side f01 p i f) (Derivation.prod (side f12 q i f) (long i f))

def scriptStatement :=
  piT (arr I (U 0)) fun t => arr (piT I fun i => seg (app t i))
  (piT (inputs t) fun p => piT (inputs t) fun q => arr (junction p q) (answer t p q))

example : CutComposition.cutAt 0 = cuts.read := rfl

example (Γ : Env) : Judges Γ CutComposition.operation scriptStatement.read :=
  CutComposition.result Γ

section
variable {Γ : Env} {z first second clip : Expr}
  (h : Judges Γ z (Horn.product first (Horn.product second clip)))
include h

example : Judges Γ (.one .fst z) first := Horn.firstOf h
example : Judges Γ (.one .fst (.one .snd z)) second := Horn.firstOf (Horn.secondOf h)
example : Judges Γ (.one .snd (.one .snd z)) clip := Horn.secondOf (Horn.secondOf h)

end
end RSTT.FlatParameters.Derivation.CutExample
