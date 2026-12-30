import FlatParameters.GlueSquarePull

namespace RSTT.FlatParameters.Derivation.GlueSquares
open TT
set_option maxRecDepth 35000
set_option maxHeartbeats 5900000
set_option pp.maxSteps 1000

open RelativeGluing (Map Glue Product mapping sub_Map productTyped glueTyped)
open Diagram38 (R RTyped record)
open TotalContraction (onTotal eachAt testAt)
variable {Γ : Env} {x a b c d f g h k u v p z : Expr}

open GlueLift (Preserves)
open TotalContraction (wkMap sub_projection projectionTyped)
open Products (pairOf pairTyped)
variable {l m n w y : Expr}

open Glue36.Applied (args B alpha atAxisTyped alphaTyped choices choicesTyped)
open GluingHorn.LocalCut (localUnary)
open TotalContraction (Detects)
variable {t e i j r s : Expr}

def low (x a w : Expr) := Glue36.Applied.source (Glue36.Applied.args x a w)
def high (x a w : Expr) := Glue36.Applied.dest (Glue36.Applied.args x a w)
def through (x a w : Expr) := alpha (Glue36.Applied.args x a w)
def output (x a w : Expr) := B (Glue36.Applied.args x a w)
def proof (x a w i j : Expr) :=
  certify (Product x) a (output x a w) (Glue36.Applied.map (Glue36.Applied.args x a w)) i j
def changed (x a w c d g i j r : Expr) :=
  destMove (Product x) a (output x a w) (proof x a w i j) (Glue x c d g) r

theorem identify (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a ((Product x).fn (.univ 0))) (hw : Judges Γ w (Categories.coherent (Product x) a))
    (hc : Judges Γ c (x.fn (.univ 0))) (hd : Judges Γ d (x.fn (.univ 0)))
    (hg : Judges Γ g (Map x c d))
    (hh : Judges Γ h (Map x (low x a w) c)) (hk : Judges Γ k (Map x (high x a w) d))
    (hi : Judges Γ i (onTotal x (low x a w) c h)) (hj : Judges Γ j (onTotal x (high x a w) d k))
    (hp : Judges Γ p (commutes x (low x a w) (through x a w) g h k)) :
    ∃ r, Judges Γ r (.two .ident (output x a w) (Glue x c d g)) := by
  have q : SubOK (Glue36.Open.context .empty 1) Γ (Glue36.Applied.args x a w) :=
    Glue36.Applied.assigned hx ha hw
  unfold output
  rw [Glue36.Applied.bundle_eq]
  exact families hx (atAxisTyped q false) (atAxisTyped q true) hc hd (alphaTyped q)
    hg hh hk hi hj hp

theorem change (hl : Judges Γ l (localUnary 0))
    (a4 : Judges Γ e (Glue36.A4.four 0)) (a5 : Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ z => ∃ k, Judges Δ k z))
    (hx : Judges (Γ.lock .flat) x (.univ 1))
    (ha : Judges (Γ.lock .flat) a ((Product x).fn (.univ 0)))
    (hu : Judges Γ u (Categories.four (Product x) a))
    (hw : Judges (Γ.lock .flat) w (Categories.coherent (Product x) a))
    (hc : Judges Γ c (x.fn (.univ 0))) (hd : Judges Γ d (x.fn (.univ 0)))
    (hg : Judges Γ g (Map x c d))
    (hr : Judges Γ r (.two .ident (output x a w) (Glue x c d g))) :
    ∃ i j, Judges Γ (changed x a w c d g i j r) (maps (Product x) a (Glue x c d g)) := by
  have q : SubOK (Glue36.Open.context .empty 1) Γ (Glue36.Applied.args x a w) :=
    Glue36.Applied.assigned hx.fromLock ha.fromLock hw.fromLock
  obtain ⟨_,⟨i,b⟩,⟨j,t⟩,_⟩ := Glue36.Applied.equivalence hl a4 a5 a6 hx ha hu hw
  have y := productTyped hx.fromLock
  have z := Glue36.Applied.targetTyped q
  have k := certifyTyped y ha.fromLock z (Glue36.Applied.mapTyped q) b t
  exact ⟨i,j,destMoveTyped y ha.fromLock z k (glueTyped hx.fromLock hc hd hg) hr⟩

end RSTT.FlatParameters.Derivation.GlueSquares
