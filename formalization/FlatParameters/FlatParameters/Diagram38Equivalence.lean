import FlatParameters.Diagram38Rounds

/-! Eliminate ♭ into each dependent identity type to obtain both
homotopies, then use the quasi-inverse theorem on the actual ♭ map.
Both family-level computations remain explicit inputs here. -/
namespace RSTT.FlatParameters.Derivation.Diagram38.Reverse
open TT LICS.Mode
open RelativeGluing (Product Glue productTyped glueTyped sub_Product sub_Glue)
open Categories (four names)
open GluingHorn.LocalCut (localUnary)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000
variable {Γ Δ : Env} {x q c a p z : Expr}

theorem extend {i : Nat} {b g f : Expr}
    (ha : Judges (Γ.lock flat) a (.univ i))
    (hg : Judges Γ g (b.fn (.one .flat a))) (hf : Judges Γ f ((Expr.one .flat a).fn b))
    (hp : Judges (Γ.snoc flat a) p (roundTrip (g.wk 0) (f.wk 0) top)) :
    Judges Γ (FlatPi.lam a p) (homotopyId (.one .flat a) g f) := by
  let d := Expr.one .flat a
  have t := roundTripTyped ((Judges.flat ha).wk d) (hg.wkFn d) (hf.wkFn d) .here
  apply Descent.onPoints ha t
  have e (x : Expr) : sub boxTop (x.wk 0) = x.wk 0 := branch_wk x
  simp only [branch,roundTrip,twice,sub,e]
  exact hp

def conclusion (x : Expr) :=
  invertible (.one .flat (input x)) (.one .flat (target x)) (.one .mapFlat (map x))

theorem criterion {l r : Expr}
    (hx : Judges (Γ.lock flat) x (.univ 1)) (hz : Branch Γ x z)
    (hl : Judges ((Γ.snoc flat (input x)).lock flat) l (left (x.wk 0) (.var 0)))
    (hr : Judges ((Γ.snoc flat (target x)).lock flat) r (right (x.wk 0) z (.var 0))) :
    ∃ k, Judges Γ k (conclusion x) := by
  have hf := forwardTyped hx
  have hg := functorTyped hx hz
  obtain ⟨_,l⟩ := leftPoint hx hz hl
  obtain ⟨_,r⟩ := rightPoint hx hz hr
  have u := extend (inputTyped hx) hg hf l
  have v := extend (targetTyped hx) hf hg r
  exact ⟨_,QuasiInverse.isEquivTyped (.flat (inputTyped hx)) (.flat (targetTyped hx)) hf hg u v⟩

theorem byGluing (hx : Judges (Γ.lock flat) x (.univ 1))
    (hc : Judges (Γ.lock flat) c (localUnary 0))
    (hl : ∃ l, Judges ((Γ.snoc flat (input x)).lock flat) l (left (x.wk 0) (.var 0)))
    (hr : ∀ z, Branch Γ x z →
      ∃ r, Judges ((Γ.snoc flat (target x)).lock flat) r (right (x.wk 0) z (.var 0))) :
    ∃ k, Judges Γ k (conclusion x) := by
  obtain ⟨z,hz⟩ := construct hx hc
  obtain ⟨_,t⟩ := hr z hz
  obtain ⟨_,u⟩ := hl
  exact criterion hx hz u t

end RSTT.FlatParameters.Derivation.Diagram38.Reverse
