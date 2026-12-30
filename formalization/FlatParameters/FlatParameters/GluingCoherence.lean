import FlatParameters.GluingInner

/-! Reinsert the square test. Coherent local lifts and the comparison
for the subtype criterion are still explicit inputs. -/

namespace RSTT.FlatParameters.Directed
open TT LICS.Mode Categories Derivation.GluingHorn
set_option maxRecDepth 24000
set_option maxHeartbeats 3400000

def coherentTest (c : Expr) := coherent (product c) (familyOn c)
def addInner (p v w : Expr) := Expr.pack (liftingTests (.one .fst p)) (innerProof p v) w
def fromCoherent (p u v w : Expr) := fromLifts p u (addInner p v w)

variable {Γ : Env} {v p u w d i : Expr}

theorem addInnerTyped (hp : Judges Γ p TT.cat) (hv : Judges Γ v (unary 0))
    (hw : Judges Γ w (coherentTest (.one .fst p))) :
    Judges Γ (addInner p v w) (liftingTests (.one .fst p)) := by
  have h := diagramsTyped (productTyped (.fst hp)) (familyOnTyped (.fst hp))
  refine .pack h (pointInner hp hv) ?_
  rw [Expr.sub_wk]
  exact hw

theorem fromCoherentTyped (hp : Judges (Γ.lock flat) p TT.cat)
    (hu : Judges Γ u SubtypeTest.comparison)
    (hv : Judges (Γ.lock flat) v (unary 0))
    (hw : Judges (Γ.lock flat) w (coherentTest (.one .fst p))) :
    Judges Γ (fromCoherent p u v w) (((Expr.one .fst p).fn TT.cat).fn (sliceOf p)) :=
  fromLiftsTyped hp hu (addInnerTyped hp hv hw)

theorem readsFromCoherent (hp : Judges (Γ.lock flat) p TT.cat)
    (hu : Judges Γ u SubtypeTest.comparison)
    (hv : Judges (Γ.lock flat) v (unary 0))
    (hw : Judges (Γ.lock flat) w (coherentTest (.one .fst p)))
    (hd : Judges Γ d ((Expr.one .fst p).fn TT.cat)) (hi : Judges Γ i I) :
    Judges Γ (reads (.one .fst p) d (name (.one .fst p)
      (.one .introFlat (insertPoints p (addInner p v w)))) i)
      (.two .ident (.one .fst (.two .app (.one .fst (.two .app (fromCoherent p u v w) d)) i))
        (family (.one .fst p) d i)) :=
  readsFromLifts hp hu (addInnerTyped hp hv hw) hd hi

end RSTT.FlatParameters.Directed
