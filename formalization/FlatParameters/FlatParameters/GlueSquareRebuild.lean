import FlatParameters.GlueSquarePath

namespace RSTT.FlatParameters.Derivation.GlueSquares
open TT
set_option maxRecDepth 35000
set_option maxHeartbeats 5900000
set_option pp.maxSteps 1000

open RelativeGluing (Map Glue Product mapping sub_Map productTyped glueTyped)
open Diagram38 (R RTyped record)
open TotalContraction (onTotal eachAt testAt)
variable {Γ : Env} {x a b c d f g h k u v p z : Expr}

theorem rebuildVariables : Conv
    (Diagram38.rebuild (.var 3) (R (.var 3) (.var 2) (.var 1) (.var 0)))
    (Glue (.var 3) (.var 2) (.var 1) (.var 0)) :=
  ((conversion _ _ 80).get (by decide +kernel)).down

theorem rebuild (x a b f : Expr) :
    Conv (Diagram38.rebuild x (R x a b f)) (Glue x a b f) := by
  have h := rebuildVariables.subst (MarkedRows.fourArgs x a b f)
  rw [Diagram38.sub_rebuild,Diagram38.sub_R,RelativeGluing.sub_Glue] at h
  exact h

theorem families (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a (x.fn (.univ 0))) (hb : Judges Γ b (x.fn (.univ 0)))
    (hc : Judges Γ c (x.fn (.univ 0))) (hd : Judges Γ d (x.fn (.univ 0)))
    (hf : Judges Γ f (Map x a b)) (hg : Judges Γ g (Map x c d))
    (hh : Judges Γ h (Map x a c)) (hk : Judges Γ k (Map x b d))
    (hu : Judges Γ u (onTotal x a c h)) (hv : Judges Γ v (onTotal x b d k))
    (hp : Judges Γ p (commutes x a f g h k)) :
    ∃ l, Judges Γ l (.two .ident (Glue x a b f) (Glue x c d g)) := by
  obtain ⟨_,e⟩ := arrows hx ha hb hc hd hf hg hh hk hu hv hp
  have p := Diagram38.sameRebuild hx (RTyped hx ha hb hf) (RTyped hx hc hd hg) e
  have t := Judges.ident ((productTyped hx).fn (.typeU 0))
    (glueTyped hx ha hb hf) (glueTyped hx hc hd hg)
  exact ⟨_,p.conv t (.two (rebuild _ _ _ _) (rebuild _ _ _ _))⟩

end RSTT.FlatParameters.Derivation.GlueSquares
