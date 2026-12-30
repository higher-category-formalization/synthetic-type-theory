import FlatParameters.Glue36Route

/-! Restrict choices on the total family to all lines at a fixed
first coordinate. Use the original proof of locality and the recorded
initial path when changing presentation. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap rows arrow slice)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 34000
set_option maxHeartbeats 6500000
set_option pp.maxSteps 650

namespace Open
namespace Through
def pick := lam (arr I I) fun k => app w (overLine x u k)
def atLine := mapTo I curve l
def provided := all (arr I I) (Passage.offer I lo P curve)
def final := Passage.target I hi P curve
def allShifts := all (arr I I) (Passage.marked I hi P curve step)
def values := Passage.pathAt I lo hi curve pick
def after := Passage.compare I lo curve introLine step (partialMove curve values)
def intended := Passage.compare I lo curve introLine step (climb x a w u)

def accepted (d : Form) := GlueLift.select I lo d (app P d)
theorem acceptedSort (Γ : Env) :
    Judges (Γ.bind LocalSelection.edge) (accepted (free 0) 1) (.univ 0) :=
  ofOld (g:=[LocalSelection.edge]) (TT.checked 145 (by decide +kernel)) (Extends.empty.bind _)
theorem offered : Conv (TT.hasLocal moving 5) (accepted atLine 5) := by
  have e : Conv (moving 5) (atLine 5) :=
    .bind (.refl _) (.trans (.two (.refl _) .beta) (.symm .beta))
  have c : Conv (TT.hasLocal moving 5) (TT.hasLocal atLine 5) :=
    convSub (s:=replaceAt 0 (moving 5)) (t:=replaceAt 0 (atLine 5))
      (by intro i; cases i with
          | zero => exact e
          | succ i => exact .refl _) (TT.hasLocal (free 0) 1)
  exact c.trans (.bind (.refl _) (.bind (.refl _)
    (.bind (.refl _) (.symm (.trans (.two .beta (.refl _)) .beta)))))

variable (Γ : Env) (n : Nat)
theorem atLineTyped : Judges (line Γ n) (atLine 5) LocalSelection.edge := by
  have j : Judges (line Γ n) (l 5) (arr I I 5) := .here
  have h := ((curveReady Γ n).wk (arr I I 4)).wk (I 5)
  exact .lam (.basic .interval) (h.app ((j.wk (I 5)).app .here))

theorem pickTyped : Judges (point Γ n) (pick 4) (provided 4) := by
  have v := (((wReady Γ n).wk (x 3)).wk (arr I I 4)).app (overReady Γ n)
  have a : Judges (line Γ n) (accepted atLine 5) (.univ 0) :=
    (acceptedSort _).inst (atLineTyped Γ n)
  exact .lam (Judges.fn (.basic .interval) (.basic .interval)) (v.conv a offered)

theorem valuesBeta : Conv (values 4) (maps 4) :=
  .bind (.refl _) (.bind (.refl _) (.two (.one (.two .beta (.refl _))) (.refl _)))

theorem startBeta : Conv (after 4) (intended 4) := by
  let convert (k : Form) := Passage.compare I lo curve introLine step (partialMove curve k)
  exact convSub (s:=replaceAt 0 (values 4)) (t:=replaceAt 0 (maps 4))
    (by intro i; cases i with
        | zero => exact valuesBeta
        | succ i => exact .refl _) (convert (free 4) 5)

end Through
end Open
end RSTT.FlatParameters.Derivation.Glue36
