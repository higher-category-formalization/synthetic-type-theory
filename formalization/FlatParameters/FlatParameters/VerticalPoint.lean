import FlatParameters.VerticalTransport

/-! Extract the equality to the original map at an arbitrary open point. -/
namespace RSTT.FlatParameters.Derivation.VerticalTransport
open TT TT.Form TT.Induction Disjunction
open GlueLift (atLines markMap mapType select pullBack)
open RelativeGluing (atEach graph product family glued)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000


open Transpose (add)
def movement (x f g h w z : Form) :=
  transportMap lo hi (app f z) (app g z) (app h z) (along I lo GlueLift.unpack x f g h w z)
def movingBody := movement (free 0) (free 1) (free 2) (free 3) (free 4) (free 5) 6
def travel (x f g h w z : Expr) :=
  sub (add (add (MarkedRows.fourArgs x f g h) w) z) movingBody

theorem atPoint {Γ : Env} {x f g h w z k : Expr} (hk : Judges Γ k (commuting x f g h w))
    (hz : Judges Γ z x) :
    Judges Γ (.one .snd (.two .app k z)) (.two .ident (travel x f g h w z) (.two .app h z)) := by
  let v := add (MarkedRows.fourArgs x f g h) w
  let q := squareEqn lo hi (app (free 1) (free 5)) (app (free 2) (free 5))
    (app (free 3) (free 5)) (along I lo GlueLift.unpack (free 0) (free 1) (free 2)
      (free 3) (free 4) (free 5)) 6
  let b := Expr.two .ident movingBody (.two .app (.var 2) (.var 0))
  have r : Judges Γ k (.bind .pi x (sub (lift v) (Products.pairOf q b))) := hk
  have a := r.app hz
  rw [← sub_replace,sub_sub,Products.sub_pairOf] at a
  have e := Categories.tailTyped a
  change Judges Γ _ (sub _ (.two .ident movingBody (.two .app (.var 2) (.var 0)))) at e
  rw [sub,sub] at e
  have u : sub (replaceAt 0 z) ∘ lift v = add v z := by
    funext i
    cases i with
    | zero => rfl
    | succ j => exact GlueLift.cancel _ _
  rw [u] at e
  exact e

end RSTT.FlatParameters.Derivation.VerticalTransport
