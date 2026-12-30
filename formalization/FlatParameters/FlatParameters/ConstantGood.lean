import FlatParameters.ConstantWedge
import FlatParameters.ConstantReady
import FlatParameters.ConstantShift

namespace RSTT.FlatParameters.Stationary
open TT Form Derivation Realization
set_option maxRecDepth 43000
set_option maxHeartbeats 15500000

def compatibility := (Constant.ready iS bS eS (LocalSelection.code CutComposition.cutAt)
  (Script.free 3) 4).raw
def projected := fst (TT.app₂ CutComposition.cutAt (free 4) Form.hi) 5
def agreeable := Expr.pack compatibility (.bind .lam I (.one .refl (atZero 5)))
  (.bind .lam I (.two .ap (.var 1) (.two .app (.basic .leTop) (.var 0))))

theorem clip : Conv projected (TT.app₂ (constant .meet) (free 4) Form.hi 5) :=
  .trans (.one (.trans (.two .beta (.refl _)) .beta)) .fst

theorem agreeableTyped (Γ : Env) : Judges (stage Γ) agreeable compatibility := by
  let Δ := stage Γ
  have q : Judges (Δ.bind I) projected I :=
    .fst (((cutActual (Δ.bind I)).app .here).app (.basic .hi))
  have f := (sTyped Γ).wkFn I
  have i := Judges.here (a:=I) (Γ:=Δ)
  have m : Judges (Δ.bind I) (TT.app₂ (constant .meet) (free 4) Form.hi 5) I :=
    ((Judges.basic .meet).app i).app (.basic .hi)
  have g := Judges.ident ((ZTyped Γ).wk I) (f.applyFn q) (f.applyFn i)
  have v := (Judges.ap f m i ((Judges.basic .leTop).app i)).conv g
    (.two (.two (.refl _) clip.symm) (.refl _))
  have u := (atZeroTyped Γ).wk I
  have p := Judges.pi (.basic .interval) (Judges.ident ((ZTyped Γ).wk I) u u)
  exact .pack (.sigma p ((Judges.pi (.basic .interval) g).wk _))
    (.lam (.basic .interval) (.refl u)) (.lam (.basic .interval) v)

end RSTT.FlatParameters.Stationary
