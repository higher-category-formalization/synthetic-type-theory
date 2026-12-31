import FlatParameters.GlueSquareRestrict
import FlatParameters.Triangle39Return

namespace RSTT.FlatParameters.Derivation.TriangleAssembly
open TT
set_option maxRecDepth 35000
set_option maxHeartbeats 5900000
set_option pp.maxSteps 1000

open RelativeGluing (Map Product Glue productTyped glueTyped)
open Triangle39 (base square pull back baseTyped squareTyped pullTyped backTyped)
open GlueSquares (low high through output maps)
open Glue36.Applied (atAxisTyped alphaTyped choices choicesTyped)
open Categories (four coherent)
open GlueLift (Preserves)
open MarkedRows (pulled pulledTyped)
open TotalContraction (onTotal Detects)
open GluingHorn.LocalCut (localUnary)
variable {Γ : Env} {x a b c d f g h k l m n p r t u v w y e : Expr}

def bottom (x a w : Expr) := low (Product x) (pull x a) w
def top (x a w : Expr) := high (Product x) (pull x a) w
def diagonal (x a w : Expr) := GlueSquares.through (Product x) (pull x a) w
def lower (x a w v : Expr) := Glue36.Applied.args x (bottom x a w) v
def A₀ (x a w v : Expr) := low x (bottom x a w) v
def A₁ (x a w v : Expr) := high x (bottom x a w) v
def F (x a w v : Expr) := GlueSquares.through x (bottom x a w) v
def H (x a w v : Expr) := Glue36.Applied.map (lower x a w v)
def B₀ (x a w v : Expr) := IteratedGlue.B₀ x (A₀ x a w v) (A₁ x a w v) (F x a w v)
def step (x a w v g : Expr) :=
  IteratedGlue.bridge x (A₀ x a w v) (A₁ x a w v) (F x a w v) g
def B₁ (x a w v c g : Expr) :=
  IteratedGlue.B₁ x (A₀ x a w v) (A₁ x a w v) c (F x a w v) g
def model (x a w v c g : Expr) := back x (B₁ x a w v c g)
def agreement (x a w v g k : Expr) :=
  GlueSquares.commutes (Product x) (bottom x a w) (diagonal x a w)
    (step x a w v g) (H x a w v) k

theorem axes (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a ((base x).fn (.univ 0)))
    (hw : Judges Γ w (coherent (Triangle39.square x) (pull x a))) :
    Judges Γ (bottom x a w) ((Product x).fn (.univ 0)) ∧
    Judges Γ (top x a w) ((Product x).fn (.univ 0)) ∧
    Judges Γ (diagonal x a w) (Map (Product x) (bottom x a w) (top x a w)) := by
  have z : SubOK (Glue36.Open.context .empty 1) Γ (Glue36.Applied.args (Product x) (pull x a) w) :=
    Glue36.Applied.assigned (productTyped hx) (pullTyped hx ha) hw
  exact ⟨atAxisTyped z false,atAxisTyped z true,alphaTyped z⟩

theorem bottomFour (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a ((base x).fn (.univ 0)))
    (hw : Judges Γ w (coherent (Triangle39.square x) (pull x a))) (ht : Judges Γ t (four (Triangle39.square x) (pull x a))) :
    ∃ m, Judges Γ m (four (Product x) (bottom x a w)) :=
  Glue36.Applied.axisFour (s:=Glue36.Applied.args (Product x) (pull x a) w)
    (Glue36.Applied.assigned (productTyped hx) (pullTyped hx ha) hw) ht false

theorem outputEq (x a w v : Expr) : output x (bottom x a w) v = B₀ x a w v :=
  Glue36.Applied.bundle_eq (lower x a w v)

end RSTT.FlatParameters.Derivation.TriangleAssembly
