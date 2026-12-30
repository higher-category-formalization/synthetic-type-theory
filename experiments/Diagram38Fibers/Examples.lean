import FlatParameters.Diagram38Fibers
import FlatParameters.Diagram38Post

/-! Restrict the gluing criterion and evaluate the inverse at a supplied arrow with endpoint paths. -/
namespace RSTT.FlatParameters.Derivation.Diagram38.Fibers.Client
open TT LICS.Mode
variable {Γ : Env} {x u v : Expr}
example {z c : Expr} (hx : Judges (Γ.lock flat) x (.univ 1))
    (hc : Judges (Γ.lock flat) c (GluingHorn.LocalCut.localUnary 0))
    (hl : ∃ l, Judges ((Γ.snoc flat (input x)).lock flat) l (Reverse.left (x.wk 0) (.var 0)))
    (hr : ∀ w, Reverse.Branch Γ x w →
      ∃ r, Judges ((Γ.snoc flat (target x)).lock flat) r (Reverse.right (x.wk 0) w (.var 0)))
    (hu : Judges (Γ.lock flat) u (x.fn TT.cat)) (hv : Judges (Γ.lock flat) v (x.fn TT.cat))
    (hz : Judges (Γ.lock flat) z (arrows x u v)) :
    ∃ a, Judges Γ a (.one .flat (lines x u v)) := by
  obtain ⟨_,t⟩ := Reverse.byGluing hx hc hl hr
  exact ⟨_,inverseAt (equivProof (atEnds hx t hu hv)) (.introFlat hz)⟩

example {s : Sub} {Δ : Env} (hs : SubOK Γ Δ s) (hx : Judges Γ x (.univ 1))
    (hu : Judges Γ u (x.fn TT.cat)) (hv : Judges Γ v (x.fn TT.cat)) :
    Judges Δ (lines (sub s x) (sub s u) (sub s v)) (.univ 1) ∧
    Judges Δ (arrows (sub s x) (sub s u) (sub s v)) (.univ 1) := by
  rw [← sub_lines,← sub_arrows]
  exact ⟨(linesTyped hx hu hv).replace hs,(arrowsTyped hx hu hv).replace hs⟩

example {b g t : Expr} (hx : Judges Γ x (.univ 1)) (hb : Judges Γ b (.univ 1))
    (hg : Judges Γ g ((ends x).fn b)) (ht : Judges Γ t (invertible (ends x) b g))
    (hu : Judges Γ u (x.fn TT.cat)) (hv : Judges Γ v (x.fn TT.cat)) :
    ∃ e, Judges Γ e (equivType (lines x u v)
      (fiber (input x) (after (input x) g (p x)) (.two .app g (pair x u v)))) :=
  ⟨_,postTyped (inputTyped hx) (endsTyped hx) hb (pTyped hx) hg ht (pairTyped hx hu hv)⟩
end RSTT.FlatParameters.Derivation.Diagram38.Fibers.Client
