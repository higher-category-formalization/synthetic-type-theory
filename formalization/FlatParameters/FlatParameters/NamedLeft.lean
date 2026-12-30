import FlatParameters.NamedAdjust

namespace RSTT.FlatParameters.Derivation.NamedArrows
open TT
set_option maxRecDepth 35000
set_option maxHeartbeats 5900000
set_option pp.maxSteps 1000

open Diagram38.Interval (X xTyped)
open Diagram38.Fibers (ends endsTyped pair pairTyped q qTyped qBeta atTarget targetEnds)
open RelativeGluing (Map sub_Map)
open Diagram38 (RTyped R source dest arrow)
variable {Γ : Env} {u v z w h r e a b : Expr}
open Diagram38.Change (move moveTyped moveRefl moveCongr sub_move recordPath)
open Diagram38 (targetTyped recordOf dataOf sourceTyped destTyped arrowTyped)

theorem expandTyped (hh : Judges Γ h (point z)) :
    Judges Γ (.bind .lam X (Display.eval h)) (point z) := by
  have t := hh.wk X
  rw [point,M,wk_subst (Map _ _ _),sub_Map,← wk_subst,← wk_subst,← wk_subst] at t
  exact .lam (xTyped Γ) (RelativeGluing.mapping t .here)

theorem fromExpanded (hw : Judges Γ w V) :
    ∃ p, Judges Γ p (.two .ident (expand w) w) := by
  have t := valueTyped hw
  have z : Judges Γ (.one .fst w) (ends X) := hw.fst
  have v := vTyped Γ
  have h := expandTyped t
  have l := reassemble z h
  have r := reassemble z t
  have e := (Judges.ap (insertTyped z) h t (.piEta t)).conv (.ident v l r)
    (.two (insertBeta _ _) (insertBeta _ _))
  obtain ⟨_,m⟩ := Expansion.eta (yTyped Γ) (tTyped Γ) hw
  exact ⟨_,v.concat l r hw e m⟩

theorem leftAt {f : Expr} (hf : Judges Γ f (V.fn W)) (k : Reads f) (hw : Judges Γ w V) :
    ∃ p, Judges Γ p (roundTrip back f w) := by
  obtain ⟨_,p⟩ := fromExpanded hw
  exact ⟨_,p.conv (.ident (vTyped Γ) ((backTyped Γ).applyFn (hf.applyFn hw)) hw)
    (.two (rewrites k w).symm (.refl _))⟩

theorem bijective {f : Expr} (hf : Judges Γ f (V.fn W)) (k : Reads (f.wk 0)) :
    ∃ p, Judges Γ p (invertible V W f) := by
  have v := vTyped Γ
  have t := wTyped Γ
  have hv := Expr.closed_wk _ 0 (vTyped .empty).scope
  have ht := Expr.closed_wk _ 0 (wTyped .empty).scope
  have hb := Expr.closed_wk _ 0 (backTyped .empty).scope
  have a := Judges.here (Γ:=Γ) (a:=V)
  have b := Judges.here (Γ:=Γ) (a:=W)
  have l := hf.wkFn V
  have r := hf.wkFn W
  rw [hv] at a
  rw [ht] at b
  rw [hv,ht] at l r
  obtain ⟨lc,c⟩ := leftAt l k a
  obtain ⟨rc,d⟩ := rightAt r k b
  refine ⟨_,QuasiInverse.isEquivTyped (l:=.bind .lam V lc) (r:=.bind .lam W rc) v t hf (backTyped Γ) ?_ ?_⟩
  · rw [homotopyId,hb]
    exact .lam v c
  · rw [homotopyId,hb]
    exact .lam t d

end RSTT.FlatParameters.Derivation.NamedArrows
