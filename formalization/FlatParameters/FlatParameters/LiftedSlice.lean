import FlatParameters.LocalDiagram
import FlatParameters.LocalTests

/-! Two pointwise conditions for the family over (C → Cat) × I
and the resulting reduction to square and line conditions. -/

namespace RSTT.FlatParameters.Directed
open TT LICS.Mode Categories Derivation.LocalFamilies
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

def simProof (p : Expr) := onProduct p (.one .fst decodeConditions) varying
def rezkProof (p : Expr) := onProduct p (.one .fst (.one .snd decodeConditions)) fixed
def liftingTests (c : Expr) := diagrams (product c) (familyOn c)
def insertPoints (p v : Expr) :=
  let c := Expr.one .fst p
  Expr.pack (tests c) (simProof p)
    (.pack (dataOf (product c) (familyOn c)) (rezkProof p) v)

variable {Γ : Env} {p d i u v : Expr}

theorem pointSimplicial (hp : Judges Γ p TT.cat) :
    Judges Γ (simProof p)
      (pointSimp (product (.one .fst p)) (familyOn (.one .fst p))) :=
  onProductTyped hp (simplicialTyped Γ) (simplicialClosure Γ) (decoderSimp Γ)

theorem pointComplete (hp : Judges Γ p TT.cat) :
    Judges Γ (rezkProof p)
      (pointRezk (product (.one .fst p)) (familyOn (.one .fst p))) :=
  onProductTyped hp (rezkTyped Γ) (rezkClosure Γ) (decoderRezk Γ)

theorem insertPointsTyped (hp : Judges Γ p TT.cat)
    (hv : Judges Γ v (liftingTests (.one .fst p))) :
    Judges Γ (insertPoints p v) (tests (.one .fst p)) := by
  have k := productTyped (.fst hp)
  have w := familyOnTyped (.fst hp)
  refine .pack (fourTyped k w) (pointSimplicial hp) ?_
  rw [Expr.sub_wk]
  refine .pack (dataTyped k w) (pointComplete hp) ?_
  rw [Expr.sub_wk]
  exact hv

def fromLifts (p u v : Expr) := fromTests p u (.one .introFlat (insertPoints p v))

theorem fromLiftsTyped (hp : Judges (Γ.lock flat) p TT.cat)
    (hu : Judges Γ u SubtypeTest.comparison)
    (hv : Judges (Γ.lock flat) v (liftingTests (.one .fst p))) :
    Judges Γ (fromLifts p u v) (((Expr.one .fst p).fn TT.cat).fn (sliceOf p)) :=
  fromTestsTyped hp hu (.introFlat (insertPointsTyped hp hv))

theorem readsFromLifts (hp : Judges (Γ.lock flat) p TT.cat)
    (hu : Judges Γ u SubtypeTest.comparison)
    (hv : Judges (Γ.lock flat) v (liftingTests (.one .fst p)))
    (hd : Judges Γ d ((Expr.one .fst p).fn TT.cat)) (hi : Judges Γ i I) :
    Judges Γ (reads (.one .fst p) d (name (.one .fst p) (.one .introFlat (insertPoints p v))) i)
      (.two .ident (.one .fst (.two .app (.one .fst (.two .app (fromLifts p u v) d)) i))
        (family (.one .fst p) d i)) :=
  readsFromTests hp hu (.introFlat (insertPointsTyped hp hv)) hd hi

end RSTT.FlatParameters.Directed
