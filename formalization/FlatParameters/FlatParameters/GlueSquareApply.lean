import FlatParameters.GlueSquareAssigned

namespace RSTT.FlatParameters.Derivation.GlueSquares
open TT
set_option maxRecDepth 35000
set_option maxHeartbeats 5900000
set_option pp.maxSteps 1000

open RelativeGluing (Map Glue Product mapping sub_Map productTyped glueTyped)
open Diagram38 (R RTyped record)
open TotalContraction (onTotal eachAt testAt)
variable {Γ : Env} {x a b c d f g h k u v p z : Expr}

def node := Expr.two .ident (record (.var 10) (.var 9) (.var 6)) (record (.var 8) (.var 7) (.var 5))

theorem atPoint (ha : Judges Γ a (.univ 0)) (hb : Judges Γ b (.univ 0))
    (hc : Judges Γ c (.univ 0)) (hd : Judges Γ d (.univ 0))
    (hf : Judges Γ f (a.fn b)) (hg : Judges Γ g (c.fn d))
    (hh : Judges Γ h (a.fn c)) (hk : Judges Γ k (b.fn d))
    (hu : Judges Γ u (invertible a c h)) (hv : Judges Γ v (invertible b d k))
    (hp : Judges Γ p (cond a f g h k)) :
    ∃ q, Judges Γ q (.two .ident (record a b f) (record c d g)) := by
  let s := args a b c d f g h k u v p
  have e : SubOK Open.scope.env Γ s := assigned ha hb hc hd hf hg hh hk hu hv hp
  have j := MarkedRows.fromOpen (σ:=Open.scope) e Open.checked
  have r := RelativeGluing.specialize ArrowIdentity.criterionChecked Γ
  have t := RelativeGluing.specialize GluingHorn.feTyped Γ
  change Judges Γ _ (sub s ((ArrowIdentity.criterion 0).fn ((GluingHorn.fe 0).fn node))) at j
  rw [sub_fn,sub_fn] at j
  rw [show sub s (ArrowIdentity.criterion 0) = ArrowIdentity.criterion 0 by
        exact fixedSub _ _ 0 (by decide +kernel) (fun _ e => False.elim (Nat.not_lt_zero _ e)),
      show sub s (GluingHorn.fe 0) = GluingHorn.fe 0 by
        exact fixedSub _ _ 0 (by decide +kernel) (fun _ e => False.elim (Nat.not_lt_zero _ e)),node,sub,Diagram38.sub_record,Diagram38.sub_record] at j
  exact ⟨_,(j.applyFn r).applyFn t⟩

end RSTT.FlatParameters.Derivation.GlueSquares
