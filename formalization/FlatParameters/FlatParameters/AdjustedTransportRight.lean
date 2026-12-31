import FlatParameters.AdjustedTransportLeft
import FlatParameters.AdjustedTransportProjection

/-! On the bottom row the normalized endpoints are precisely those
of the transport used in the first gluing. -/
namespace RSTT.FlatParameters.Derivation.AdjustedTransport.Normal
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (Product)
open TriangleAssembly (choicesOver H step bottom finalEdge)
open Triangle39 (w₀)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

def rhs := two action (app r hi) (Path.run I lo hi family action r seg T low hi high (free 5))
def back (n : Nat) :=
  let x := X n
  let a := A n
  let w := W n
  let c := choicesOver x w
  let v := w₀ x w
  let p := Expr.pack (Product x) (Z n) (T n)
  evaluate (TriangleAssembly.step x a c v (finalEdge x a w)) p (evaluate (TriangleAssembly.H x a c v) p (free 5 n))
def reduced (n : Nat) :=
  let x := X n
  let a := A n
  let w := W n
  let b := bottom x a (choicesOver x w)
  evaluate (finalEdge x a w) (Z n) (Projection.result x b (w₀ x w) (Z n) (T n) (free 5 n))

theorem project (n : Nat) : Conv (back n) (reduced n) :=
  .trans (IteratedGlue.bridgeBeta _ _ _ _ _ _ _)
    (.two (.two (.refl _) .fst) (Projection.apply _ _ _ _ _ _))


open Promotion.Rho.Outer.Ordinary.Seam.Reinsert.Square

def row : Form := fun n => bottom (X n) (A n) (choicesOver (X n) (W n))
def firstChoice : Form := fun n => w₀ (X n) (W n)
def bottomLine := Transport35.vertical X row Z
def bottomAction := Glue36.forward X row firstChoice Z
def pathMove := Glue36.move I lo hi bottomLine bottomAction T hi seg low high (free 5)
def rawMove (n : Nat) :=
  Projection.result (X n) (row n) (firstChoice n) (Z n) (T n) (free 5 n)
theorem moveBeta : Conv (rawMove 6) (pathMove 6) :=
  .trans (.two .beta (.refl _)) .beta


open Triangle39 (coordinates)
def highFiber (n : Nat) := Expr.two .app (A n)
  (Triangle39.point (X n) (Z n) (coordinates (.basic .hi) (.basic .lo)))
def alongHigh (n : Nat) := Expr.two .app (W n) (.bind .lam Triangle.I
  (Triangle39.point (X (n+1)) (Z (n+1)) (coordinates (.basic .hi) (.var 0))))
def endMap (n : Nat) := Expr.bind .lam (highFiber n)
  (.two .app (.one .fst (.two .app (alongHigh (n+1)) (.var 0))) (.basic .hi))
theorem hiAction : Conv (app action (app r hi) 6) (endMap 6) :=
  .trans .beta (.bind
    (.trans .beta (.two (.refl _) (.pack (.refl _) (.refl _) (rBeta (.basic .hi) (.basic .lo)))))
    (.two (.one (.two (.two (.refl _) (.bind (.refl _)
      (.pack (.refl _) (.refl _) (rBeta (.basic .hi) (.var 0))))) (.refl _))) (.refl _)))
theorem hiChosen : Conv (.two .app (Triangle39.w₁ (X 7) (W 7)) (Transport35.along X Z 7))
    (alongHigh 7) :=
  .trans (afterBeta _ _ _ _) (.two (.refl _) (.trans (powBeta _ _ _)
    (.bind (.refl _) (.trans (.two (.refl _) .beta)
      (.trans (Triangle39.rightAxisBeta (X 8) (.pack (Product (X 8)) (Z 8) (.var 0)))
        (.pack (.refl _) .fst (.two (.refl _) .snd)))))))
theorem hiArrow : Conv (.two .app (finalEdge (X 6) (A 6) (W 6)) (Z 6)) (endMap 6) :=
  .trans .beta (.bind (.trans .beta
    (.trans (Triangle39.rightRowBeta (X 6) (A 6) (.pack (Product (X 6)) (Z 6) (.basic .lo)))
      (.two (.refl _) (.pack (.refl _) .fst (.two (.refl _) .snd)))))
    (.two (.one (.two (.trans .beta hiChosen) (.refl _))) (.refl _)))
theorem edgeVia : Conv (app action (app r hi) 6)
    (.two .app (finalEdge (X 6) (A 6) (W 6)) (Z 6)) :=
  hiAction.trans hiArrow.symm
theorem bottomVia : Conv (Path.low I lo family r 6) (bottomLine 6) :=
  .bind (.refl _) (.trans (.trans .beta (.two (.refl _)
    (.pack (.refl _) (.refl _) (rBeta (.var 0) (.basic .lo)))))
    (.symm (.trans (Triangle39.lowRowBeta (X 7) (A 7) (.pack (Product (X 7)) (Z 7) (.var 0)))
      (.two (.refl _) (.pack (.refl _) .fst (.two (.two (.refl _) .snd) (.refl _)))))))
def traceLow (n : Nat) := Expr.two .app (W n) (.bind .lam Triangle.I
  (Triangle39.point (X (n+1)) (Z (n+1)) (coordinates (app seg (free n) (n+1)) (.basic .lo))))
theorem lowAction : Conv (app W (line (Path.base I lo r seg)) 7) (traceLow 7) :=
  .two (.refl _) (.bind (.refl _) (.pack (.refl _) (.refl _)
    (.trans .beta (rBeta (app seg (free 7) 8) (.basic .lo)))))
theorem lowChosen : Conv (app firstChoice (Glue36.overLine X Z seg) 7) (traceLow 7) :=
  .trans (afterBeta _ _ _ _) (.two (.refl _) (.trans (powBeta _ _ _)
    (.bind (.refl _) (.trans (.two (.refl _) .beta)
      (.trans (Triangle39.bottomAxisBeta (X 8)
        (.pack (Product (X 8)) (Z 8) (app seg (free 7) 8)))
        (.pack (.refl _) .fst (.two (.two (.refl _) .snd) (.refl _))))))))
theorem applyVia : Conv (app action (Path.base I lo r seg) 6) (app bottomAction seg 6) :=
  .trans .beta (.trans (.bind
    (.trans (.two (.refl _) .beta) (.trans (.symm .beta) (.two bottomVia (.refl _))))
    (.two (.one (.two (.trans lowAction lowChosen.symm) (.refl _))) (.refl _))) (.symm .beta))

theorem morph {a b v u : Expr} (x y p : Expr) (hc : Conv a b) (hv : Conv v u) :
    Conv (Display.carry 0 Triangle.I a x v y p) (Display.carry 0 Triangle.I b x u y p) :=
  .two (.two (.two (.two (.refl _) (.bind (.refl _)
    (.bind (.refl _) (.two (convWk (convWk hc)) (.refl _))))) hv) (.refl _)) (.refl _)

theorem matching : Conv (rhs 6) (reduced 6) :=
  .two edgeVia (.trans (morph _ _ _ bottomVia
    (.two applyVia (morph _ _ _ bottomVia (.refl _)))) moveBeta.symm)

theorem right : Conv (rhs 6) (back 6) := matching.trans (project 6).symm
end RSTT.FlatParameters.Derivation.AdjustedTransport.Normal
