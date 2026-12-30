import FlatParameters.NamedForward
import FlatParameters.Glue38

namespace RSTT.FlatParameters.Derivation.NamedArrows
open TT
set_option maxRecDepth 35000
set_option maxHeartbeats 5900000
set_option pp.maxSteps 1000

open Diagram38.Interval (X xTyped)
open Diagram38.Fibers (ends endsTyped pair pairTyped q qTyped qBeta atTarget targetEnds)
open RelativeGluing (Map sub_Map)
open Diagram38 (RTyped R source dest arrow)
variable {Γ : Env} {u v z w h r e a b : Expr}
open Diagram38.Change (move moveTyped moveRefl moveCongr sub_move recordPath)
open Diagram38 (targetTyped recordOf dataOf sourceTyped destTyped arrowTyped)

theorem tripleCongr {u' v' h' : Expr} (p : Conv u u') (q : Conv v v') (l : Conv h h') :
    Conv (triple u v h) (triple u' v' h') := by
  have c : Conv (Display.eval (D u)) (Display.eval (D u')) :=
    .two (convWk (.two (.refl _) p)) (.refl _)
  exact .bind (.refl _) (.pack (.refl _) c (.pack
    (.bind (.refl _) (.bind (convWk c) (.refl _)))
    (.two (convWk (.two (.refl _) q)) (.refl _)) (.two (convWk l) (.refl _))))

theorem computed (r : Expr) :
    let w := Expr.two .app back r
    Conv (triple (.one .fst (.one .fst w)) (.one .snd (.one .fst w)) (.one .snd w))
      (triple (.one .fst (src r)) (.one .fst (dst r)) (adjust r)) :=
  let l : Conv (.one .fst (.two .app back r)) (atTarget X r) :=
    .trans (.one (backBeta r)) .fst
  tripleCongr (.trans (.one l) .fst) (.trans (.one l) .snd) (.trans (.one (backBeta r)) .snd)

theorem rightAt {f : Expr} (hf : Judges Γ f (V.fn W)) (k : Reads f) (hr : Judges Γ r W) :
    ∃ p, Judges Γ p (roundTrip f back r) := by
  have x := xTyped Γ
  have t := recordOf hr
  have l := (dataOf hr).fst
  have j := (Categories.tailTyped (dataOf hr)).fst
  have d := dTyped l.fst
  have c := dTyped j.fst
  have z := Diagram38.sourceTyped x t
  have y := destTyped x t
  have g := arrowTyped x t
  have b := moveTyped x z y d c g (pathOfFiber l) (pathOfFiber j)
  have e := recordPath x z y d c g (pathOfFiber l) (pathOfFiber j)
  have a := x.fn (Diagram38.arrowTypeTyped Γ)
  have eq := a.concat (RTyped x d c b) (RTyped x z y g) t e (Diagram38.etaTyped x t)
  have w := hf.applyFn ((backTyped Γ).applyFn hr)
  have u := (k (.two .app back r)).edge.trans (computed r)
  exact Diagram38.targetExt x w hr (eq.conv (.ident a (recordOf w) t) (.two u.symm (.refl _)))

end RSTT.FlatParameters.Derivation.NamedArrows
