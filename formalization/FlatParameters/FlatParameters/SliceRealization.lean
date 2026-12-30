import FlatParameters.CoherentRealization
import FlatParameters.SliceComputation

/-! Propagate the local realization test to the slice construction.
The flat tests on the glued family are still required. -/
namespace RSTT.FlatParameters.Directed
open TT LICS.Mode
variable {Γ : Env} {p d u v i : Expr}

def fromDiagrams (p u v : Expr) := fromTests p (Realization.comparisonProof u) v

theorem fromDiagramsTyped (hp : Judges (Γ.lock flat) p TT.cat)
    (hu : Judges (Realization.context .empty) u Realization.needed)
    (hv : Judges Γ v (.one .flat (tests (.one .fst p)))) :
    Judges Γ (fromDiagrams p u v) (((Expr.one .fst p).fn TT.cat).fn (sliceOf p)) :=
  fromTestsTyped hp (Realization.comparison hu Γ) hv

theorem readsDiagrams (hp : Judges (Γ.lock flat) p TT.cat)
    (hu : Judges (Realization.context .empty) u Realization.needed)
    (hv : Judges Γ v (.one .flat (tests (.one .fst p))))
    (hd : Judges Γ d ((Expr.one .fst p).fn TT.cat)) (hi : Judges Γ i I) :
    Judges Γ (reads (.one .fst p) d (name (.one .fst p) v) i)
      (.two .ident (.one .fst (.two .app (.one .fst (.two .app (fromDiagrams p u v) d)) i))
        (family (.one .fst p) d i)) :=
  readsFromTests hp (Realization.comparison hu Γ) hv hd hi
end RSTT.FlatParameters.Directed
