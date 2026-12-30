import FlatParameters.NamesThick

/-! A concrete contractible object of U₁ with the chosen center
(I, refl I). Its construction uses the identity eliminator. -/
namespace RSTT.FlatParameters.Derivation.Diagram38.Interval
open TT
open RelativeGluing (Product productTyped)
set_option maxRecDepth 32000
set_option maxHeartbeats 4200000
variable {Γ : Env} {y f g a j : Expr}

def I := Expr.basic .interval
def X := SmallNames.point I
def center := SmallNames.root I

theorem xTyped (Γ : Env) : Judges Γ X (.univ 1) :=
  SmallNames.pointTyped (.basic .interval)
theorem centerTyped (Γ : Env) : Judges Γ center X :=
  SmallNames.rootTyped (.basic .interval)

namespace Core
open Script
def base (i : Script) := point (U 0) i
def origin (i : Script) := root (U 0) i
def rule := piT (U 0) fun i => piT (base i) (path (origin i))
def move := lam (U 0) fun i => snd (app (app (based 1) (U 0)) i)
theorem moveTyped : Every .empty move.read rule.read :=
  verified (t:=move) (a:=rule) 95 (by unfold derivable; decide +kernel)
end Core

def walk := Expr.two .app Core.move.read I
def contract := Expr.pack (contraction X) center walk
theorem walkTyped (Γ : Env) : Judges Γ walk (.bind .pi X (identAt center)) :=
  (RelativeGluing.specialize Core.moveTyped Γ).app (.basic .interval)
theorem contractTyped (Γ : Env) : Judges Γ contract (contraction X) := by
  refine .pack (contractionTyped (xTyped Γ)) (centerTyped Γ) ?_
  exact walkTyped Γ

theorem walkAt (ha : Judges Γ a X) :
    Judges Γ (.two .app walk a) (.two .ident center a) := (walkTyped Γ).app ha

end RSTT.FlatParameters.Derivation.Diagram38.Interval
