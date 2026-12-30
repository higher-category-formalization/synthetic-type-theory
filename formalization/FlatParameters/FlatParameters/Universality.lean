import FlatParameters.CanonicalFlat
import FlatParameters.PullSubstitution

/-! The canonical map in Definition 16 is invertible in open flat
contexts. Both embeddings and the comparison square are derived. -/
namespace RSTT.FlatParameters.Space
open TT LICS.Mode
variable {Γ : Env} {x : Expr}
set_option maxRecDepth 8000
set_option maxHeartbeats 900000

def classifyMap (x : Expr) := Expr.one .mapFlat (assign x)
def universal (x : Expr) :=
  Specified.apply 1 (.one .flat (maps x)) (.one .flat (families x)) (.one .flat (base x))
    (.one .mapFlat (forget x)) (.one .mapFlat (underlying x)) (classifyMap x)
    (FlatPi.lam (base x) (firstProp (x.wk 0) (.var 0)))
    (FlatPi.lam (base x) (secondProp (x.wk 0) (.var 0)))
    (FlatPi.lam (base x) (square (x.wk 0) (.var 0)))
    (Specified.triangleTerm (maps x) (forget x))

theorem sub_classifyMap (s : Sub) (x : Expr) :
    sub s (classifyMap x) = classifyMap (sub s x) := by
  rw [classifyMap,sub,sub_assign]; rfl

theorem universalTyped (hx : Judges (Γ.lock flat) x (.univ 1)) :
    Judges Γ (universal x) (invertible (.one .flat (maps x)) (.one .flat (families x))
      (classifyMap x)) := by
  have a := mapsTyped hx
  have b := familiesTyped hx
  have c := baseTyped hx
  have f := forgetTyped hx
  have g := underlyingTyped hx
  have k := assignTyped hx
  have w : Judges ((Γ.snoc flat (base x)).lock flat) (.var 0) (base (x.wk 0)) := by
    rw [← wk_base]
    exact Judges.top (bottom _)
  have l := hx.wkLock (base x) flat
  refine Specified.applyTyped (.flat a) (.flat b) (.flat c) (.mapFlat f) (.mapFlat g)
    (.mapFlat k) (Descent.embedding a c f ?_) (Descent.embedding b c g ?_)
    (Descent.allTyped a b c f g ?_) (Specified.triangleTyped a c f g k ?_)
  · rw [wk_maps,wk_forget]; exact firstPropTyped l w
  · rw [wk_families,wk_underlying]; exact secondPropTyped l w
  · rw [wk_maps,wk_families,wk_forget,wk_underlying]; exact squareTyped l w
  · rw [wk_underlying,wk_assign,wk_forget]; exact assignBeta _ _

theorem definition16 (hx : Judges (Γ.lock flat) x (.univ 1)) :
    Judges Γ (.pack (equivType (.one .flat (maps x)) (.one .flat (families x)))
      (classifyMap x) (universal x))
      (equivType (.one .flat (maps x)) (.one .flat (families x))) :=
  packEquiv (.flat (mapsTyped hx)) (.flat (familiesTyped hx)) (.mapFlat (assignTyped hx))
    (universalTyped hx)

end RSTT.FlatParameters.Space
