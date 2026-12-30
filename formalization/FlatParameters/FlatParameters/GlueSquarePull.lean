import FlatParameters.GlueSquareTransport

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

open IteratedGlue (pullMap reindex)
theorem pullAt (hx : Judges Γ x (.univ 1)) (hy : Judges Γ y (.univ 1))
    (ha : Judges Γ a (x.fn (.univ 0))) (hb : Judges Γ b (x.fn (.univ 0)))
    (hf : Judges Γ f (Map x a b)) (hm : Judges Γ m (onTotal x a b f))
    (hk : Judges Γ k (y.fn x)) (hz : Judges Γ z y) :
    ∃ t, Judges Γ t (eachAt (after y a k) (after y b k) (after y f k) z) := by
  obtain ⟨_,p⟩ := pointwise hx ha hb hf hm
  have q := each (hk.applyFn hz) p
  have h := invertibleTyped ((hy.after ha hk).applyFn hz) ((hy.after hb hk).applyFn hz)
    (mapping (pullMap hy ha hb hf hk) hz)
  exact ⟨_,q.conv h (.symm (GluingHorn.mapCongr
    (afterBeta _ _ _ _) (afterBeta _ _ _ _) (afterBeta _ _ _ _)))⟩

theorem pullTotal (hx : Judges Γ x (.univ 1)) (hy : Judges Γ y (.univ 1))
    (ha : Judges Γ a (x.fn (.univ 0))) (hb : Judges Γ b (x.fn (.univ 0)))
    (hf : Judges Γ f (Map x a b)) (hm : Judges Γ m (onTotal x a b f))
    (hk : Judges Γ k (y.fn x)) :
    ∃ t, Judges Γ t (onTotal y (after y a k) (after y b k) (after y f k)) := by
  let d := Display.total y (after y b k)
  have z := Judges.here (Γ:=Γ) (a:=Display.total y (after y b k))
  rw [Display.wk_total,wk_after] at z
  have l := hx.wk d
  have r := hy.wk d
  have u := ha.wkFn d
  have v := hb.wkFn d
  have w := wkMap hf d
  have i := hk.wkFn d
  obtain ⟨_,j⟩ := pullAt l r u v w (wkTotal hm d) i z.fst
  obtain ⟨t,b'⟩ := TotalContraction.transfer (by decide) r (r.after u i)
    (r.after v i) (pullMap r u v w i) z j
  refine ⟨.bind .lam d t,.lam (Display.totalTyped hy (hy.after hb hk)) ?_⟩
  simp only [wk_subst,Display.sub_total,sub_projection,sub_after] at b' ⊢
  exact b'

theorem pull (hx : Judges Γ x (.univ 1)) (hy : Judges Γ y (.univ 1))
    (ha : Judges Γ a (x.fn (.univ 0))) (hb : Judges Γ b (x.fn (.univ 0)))
    (hw : Judges Γ w (maps x a b)) (hk : Judges Γ k (y.fn x)) :
    ∃ t, Judges Γ t (maps y (after y a k) (after y b k)) ∧
      Conv (.one .fst t) (after y (.one .fst w) k) := by
  have p := read hw
  obtain ⟨_,i⟩ := pullTotal hx hy ha hb hw.fst (Categories.tailTyped p) hk
  exact ⟨_,certifyTyped hy (hy.after ha hk) (hy.after hb hk) (pullMap hy ha hb hw.fst hk)
    (reindex hy ha hb hw.fst hk p.fst) i,.fst⟩

end RSTT.FlatParameters.Derivation.GlueSquares
