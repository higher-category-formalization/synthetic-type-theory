import FlatParameters.Diagram38Return
import FlatParameters.Diagram38

/-! Two family-level computations in the flat contexts give the
pointwise inverse laws on introduced points of the two modal types. -/
namespace RSTT.FlatParameters.Derivation.Diagram38.Reverse
open TT LICS.Mode
open RelativeGluing (Product Glue productTyped glueTyped sub_Product sub_Glue)
open Categories (four names)
open GluingHorn.LocalCut (localUnary)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000
variable {Γ Δ : Env} {x q c a p z : Expr}

def left (x d : Expr) :=
  Expr.two .ident (decoded x d) (glued x (.two .app (map x) d))
def right (x z q : Expr) := Expr.two .ident (.two .app (map x) (.one .fst z)) q
def top := Expr.one .introFlat (.var 0)

theorem variableD (Γ : Env) (x : Expr) :
    Judges ((Γ.snoc flat (input x)).lock flat) (.var 0) (input (x.wk 0)) := by
  have h : (input x).wk 0 = input (x.wk 0) := by simp only [wk_subst,sub_input]
  rw [← h]
  exact .top (bottom _)

variable (hx : Judges (Γ.lock flat) x (.univ 1)) (hz : Branch Γ x z)
include hx hz

theorem leftPoint {l : Expr}
    (hl : Judges ((Γ.snoc flat (input x)).lock flat) l (left (x.wk 0) (.var 0))) :
    ∃ k, Judges (Γ.snoc flat (input x)) k
      (roundTrip ((functor x z).wk 0) ((forward x).wk 0) top) := by
  have e := hx.wkLock (input x) flat
  have d := variableD Γ x
  have b := wk_branch hz (input x) flat
  have q := (mapTyped e).applyFn d
  obtain ⟨k,t⟩ := returnAt e b q (decodedTyped e d) (nameTyped e d) hl
  rw [wk_functor,wk_forward]
  have h := roundTripTyped (.flat (inputTyped e)) (functorTyped e b)
    (forwardTyped e) (.introFlat d)
  exact ⟨k,t.conv h (.two (.two (.refl _) (forwardBeta _ _).symm) (.one .fst))⟩

theorem rightPoint {r : Expr}
    (hr : Judges ((Γ.snoc flat (target x)).lock flat) r (right (x.wk 0) z (.var 0))) :
    ∃ k, Judges (Γ.snoc flat (target x)) k
      (roundTrip ((forward x).wk 0) ((functor x z).wk 0) top) := by
  have e := hx.wkLock (target x) flat
  have q := variableQ Γ x
  have d : Judges ((Γ.snoc flat (target x)).lock flat) (.one .fst z) (input (x.wk 0)) :=
    Judges.fst hz
  have t := boxPath (targetTyped e) ((mapTyped e).applyFn d) q hr
  have u : Judges (Γ.snoc flat (target x)) ((functor x z).wk 0) (signature (x.wk 0)) := by
    rw [wk_functor]
    exact functorTyped e (wk_branch hz (target x) flat)
  rw [wk_forward]
  have h := roundTripTyped (.flat (targetTyped e)) (forwardTyped e) u (.introFlat q)
  have c := (Conv.two (o:=.app) (.refl (forward (x.wk 0))) (betaTop x z)).trans
    (forwardBeta _ _)
  exact ⟨_,t.conv h (.two c.symm (.refl _))⟩

end RSTT.FlatParameters.Derivation.Diagram38.Reverse
