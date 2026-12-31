import FlatParameters.Preserved38Open

/-! Comparison of the two endpoint images at the actual category
decoder. All Segal, Rezk and lift data are derived for its fibers. -/
namespace RSTT.FlatParameters.Derivation.Preserved38
open TT
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 3000
open HomEndpoints (separate)

def catOp := Expr.two .app
  (evaluate (evaluate intervalOp TT.cat TT.objects)
    (Realization.inferAt TT.cat Triangle.universal)
    (.one .fst (.one .snd Categories.decodeConditions)))
  (.one .snd (.one .snd (.one .snd Categories.decodeConditions)))
theorem catTyped (Γ : Env) : Judges Γ catOp (action TT.cat TT.objects) := by
  have c := Categories.categoryTyped Γ
  have d := Categories.objectsTyped Γ
  have f := Realization.inferTyped c d (Triangle.universalTyped Γ)
  exact (((opened c d).applyFn f).applyFn (Categories.decoderRezk Γ)).applyFn
    (Categories.decoderCoherent Γ)

def imageAt (a b m : Expr) := image TT.cat TT.objects m a b
def comparison (m a b q k : Expr) := operate catOp m a b q k
theorem compare {Γ : Env} {m a b q k : Expr}
    (hm : Judges Γ m (acts TT.cat TT.objects))
    (ha : Judges Γ a TT.cat) (hb : Judges Γ b TT.cat)
    (hq : Judges Γ q (separate TT.cat a b).power)
    (hk : Judges Γ k (GlueLift.Preserves I
      (after I TT.objects (source q)) (after I TT.objects (target q)) (line q m))) :
    Judges Γ (comparison m a b q k)
      (.two .ident (.two .app (imageAt a b m) (.two .app q lo))
        (.two .app (imageAt a b m) (.two .app q hi))) :=
  applyAction (catTyped Γ) hm ha hb hq hk

end RSTT.FlatParameters.Derivation.Preserved38
