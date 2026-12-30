import FlatParameters.Diagram38Compose
import FlatParameters.Diagram38Equivalence

/-! Project an actual Cat-valued arrow onto the contractible parameter
and apply the classifier. This identifies the particular flat map. -/
namespace RSTT.FlatParameters.Derivation.Diagram38.Projection
open TT LICS.Mode
set_option maxRecDepth 34000
set_option maxHeartbeats 5800000
variable {Γ : Env} {a b c f g h p q : Expr} {i j k : Nat}

open Interval (X xTyped)

def frame := after TT.cat.power (map X) (Interval.project TT.cat)
def statement := invertible (.one .flat TT.cat.power) (.one .flat (target X)) (.one .mapFlat frame)

theorem powerTyped (Γ : Env) : Judges Γ TT.cat.power (.univ 1) :=
  Interval.arrowsTyped (Categories.categoryTyped Γ)

theorem frameTyped (Γ : Env) : Judges Γ frame (TT.cat.power.fn (target X)) :=
  (powerTyped Γ).after (mapTyped (xTyped Γ)) (Interval.projectTyped (Categories.categoryTyped Γ))

theorem flatProjection (Γ : Env) :
    ∃ h, Judges Γ h (invertible (.one .flat TT.cat.power)
      (.one .flat (Diagram38.input X)) (.one .mapFlat (Interval.project TT.cat))) := by
  have y := Categories.categoryTyped (Γ.lock flat)
  have p := Interval.projectTyped y
  have e := Interval.evaluateTyped y
  have a := Interval.arrowsTyped y
  have b := Interval.linesTyped y
  have l := FlatEquiv.liftTyped a e p (Interval.lineRightTyped y)
  have r := FlatEquiv.liftTyped b p e (Interval.lineLeftTyped y)
  exact ⟨_,QuasiInverse.isEquivTyped (.flat a) (.flat b) (.mapFlat p) (.mapFlat e) l r⟩

theorem projected (ht : Judges Γ p (Reverse.conclusion X)) :
    ∃ t, Judges Γ t statement := by
  have x := xTyped (Γ.lock flat)
  have ha := powerTyped (Γ.lock flat)
  have hb := inputTyped x
  have hc := targetTyped x
  have hf := Interval.projectTyped (Categories.categoryTyped (Γ.lock flat))
  have hg := mapTyped x
  obtain ⟨_,e⟩ := flatProjection Γ
  obtain ⟨_,u⟩ := compose (.flat ha) (.flat hb) (.flat hc) (.mapFlat hf) (.mapFlat hg) e ht
  obtain ⟨_,v⟩ := agrees ha hc hf hg
  exact along (.flat ha) (.flat hc) ((Judges.flat ha).after (.mapFlat hg) (.mapFlat hf))
    (.mapFlat (frameTyped _)) u v

end RSTT.FlatParameters.Derivation.Diagram38.Projection
