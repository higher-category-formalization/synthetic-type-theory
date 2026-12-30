import FlatParameters.SliceRealization
open RSTT RSTT.TT RSTT.FlatParameters
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
variable {Γ : Env} {p b u v x h r : Expr}

example (hb : Judges Γ b TT.cat) :
    Judges Γ (Triangle.atConstant Triangle.universal b)
      (Derivation.Horn.segalType (.two .app TT.objects b)) :=
  Triangle.universalSegal hb

example : Judges Γ Realization.result Realization.resultType :=
  Realization.resultTyped Γ

example (hu : Judges (Realization.context .empty) u Realization.needed)
    (hx : Judges Γ x (.univ 1)) (hh : Judges Γ h (x.fn (.univ 0)))
    (hr : Judges Γ r (Categories.pointRezk x h))
    (hv : Judges Γ v (Triangle.inner x h)) :
    Judges Γ (LocalSelection.coherentProof x h (Realization.allLines u x h r v))
      (Test.prop (Categories.coherent x h)) :=
  Realization.coherent hu hx hh hr hv

example (hu : Judges (Realization.context .empty) u Realization.needed) :
    Judges Γ (SubtypeTest.byPaths (Realization.forPairs u))
      (.bind .pi (.univ 0) (Test.prop TT.catTest)) := Realization.subtype hu Γ

example (hp : Judges (Γ.lock .flat) p TT.cat)
    (hu : Judges (Realization.context .empty) u Realization.needed)
    (hv : Judges Γ v (.one .flat (Directed.tests (.one .fst p)))) :
    Judges Γ (Directed.fromDiagrams p u v)
      (((Expr.one .fst p).fn TT.cat).fn (Directed.sliceOf p)) :=
  Directed.fromDiagramsTyped hp hu hv

#print axioms RSTT.FlatParameters.Realization.coherent
#print axioms RSTT.FlatParameters.Realization.subtype
#print axioms RSTT.FlatParameters.Directed.readsDiagrams
