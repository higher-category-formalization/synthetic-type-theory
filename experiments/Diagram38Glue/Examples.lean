import FlatParameters.Diagram38Equivalence

open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open TT LICS.Mode Diagram38
open RelativeGluing (Product)
namespace Diagram38Glue
variable {Γ Δ : Env} {x q c z l r : Expr}

/-- The same branch works under an arbitrary well-typed substitution. -/
example {s : Sub} (hx : Judges (Γ.lock flat) x (.univ 1))
    (hc : Judges (Γ.lock flat) c (GluingHorn.LocalCut.localUnary 0))
    (hs : SubOK Γ Δ s) (hq : Judges (Δ.lock flat) q (target (sub s x))) :
    ∃ g u, Judges Γ g ((Expr.one .flat (target x)).fn (.one .flat (input x))) ∧
      Judges (Δ.lock flat) u (Categories.names (Product (sub s x)) (Reverse.glued (sub s x) q)) ∧
      Conv (FlatPi.app (sub s g) q) (.one .introFlat (.one .fst u)) := by
  obtain ⟨z,b⟩ := Reverse.construct hx hc
  have t := Reverse.evaluateAt (Reverse.substitute b hs) hq
  refine ⟨_,_,Reverse.functorTyped hx b,t,?_⟩
  rw [Reverse.sub_functor]
  exact Reverse.beta _ _ _

/-- Under the two computation hypotheses the forward term itself
can be packaged with a proof that all its fibers are contractible. -/
example (hx : Judges (Γ.lock flat) x (.univ 1)) (hz : Reverse.Branch Γ x z)
    (hl : Judges ((Γ.snoc flat (input x)).lock flat) l (Reverse.left (x.wk 0) (.var 0)))
    (hr : Judges ((Γ.snoc flat (target x)).lock flat) r (Reverse.right (x.wk 0) z (.var 0))) :
    ∃ k, Judges Γ (.pack (equivType (.one .flat (input x)) (.one .flat (target x)))
        (.one .mapFlat (Diagram38.map x)) k)
      (equivType (.one .flat (input x)) (.one .flat (target x))) := by
  obtain ⟨_,h⟩ := Reverse.criterion hx hz hl hr
  exact ⟨_,packEquiv (.flat (inputTyped hx)) (.flat (targetTyped hx)) (forwardTyped hx) h⟩

end Diagram38Glue
