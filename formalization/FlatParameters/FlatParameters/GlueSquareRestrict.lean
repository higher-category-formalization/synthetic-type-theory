import FlatParameters.GlueSquareCompare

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

open Glue36.Applied (args B alpha atAxisTyped alphaTyped choices choicesTyped)
open GluingHorn.LocalCut (localUnary)
open TotalContraction (Detects)
variable {t e i j r s : Expr}

theorem restriction (hl : Judges Γ l (localUnary 0))
    (a4 : Judges Γ e (Glue36.A4.four 0)) (a5 : Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ z => ∃ k, Judges Δ k z))
    (hx : Judges (Γ.lock .flat) x (.univ 1))
    (ha : Judges (Γ.lock .flat) a ((Product x).fn (.univ 0)))
    (hu : Judges Γ u (Categories.four (Product x) a))
    (hw : Judges (Γ.lock .flat) w (Categories.coherent (Product x) a))
    (hc : Judges Γ c (x.fn (.univ 0))) (hd : Judges Γ d (x.fn (.univ 0)))
    (hg : Judges Γ g (Map x c d))
    (hh : Judges Γ h (Map x (low x a w) c)) (hk : Judges Γ k (Map x (high x a w) d))
    (hi : Judges Γ i (onTotal x (low x a w) c h)) (hj : Judges Γ j (onTotal x (high x a w) d k))
    (hp : Judges Γ p (commutes x (low x a w) (through x a w) g h k))
    (hy : Judges Γ y (.univ 1)) (ht : Judges Γ t (y.fn (Product x)))
    {a' e' : Expr} (ha' : Judges Γ a' (y.fn (.univ 0)))
    (he : Judges Γ e' (.two .ident (after y a t) a')) :
    let b := after y (Glue x c d g) t
    ∃ r n m v,
      Judges Γ r (.two .ident (output x a w) (Glue x c d g)) ∧
      Judges Γ (changed x a w c d g n m r) (maps (Product x) a (Glue x c d g)) ∧
      Conv (.one .fst v) (after y (.one .fst (changed x a w c d g n m r)) t) ∧
      Judges Γ v (maps y (after y a t) b) ∧
      Judges Γ (sourceMove y (after y a t) b v a' e') (maps y a' b) := by
  have j₀ := hx.fromLock
  have b := glueTyped j₀ hc hd hg
  obtain ⟨r,m⟩ := identify j₀ ha.fromLock hw.fromLock hc hd hg hh hk hi hj hp
  obtain ⟨n,o,z⟩ := change hl a4 a5 a6 hx ha hu hw hc hd hg m
  obtain ⟨v,y₀,d₀⟩ := pull (productTyped j₀) hy ha.fromLock b z ht
  exact ⟨r,n,o,v,m,z,d₀,y₀,
    sourceMoveTyped hy (hy.after ha.fromLock ht) (hy.after b ht) y₀ ha' he⟩

theorem preserves (hw : Judges Γ w (maps x a b)) :
    Judges Γ (.one .fst w) (Map x a b) ∧
    Judges Γ (.one .fst (.one .snd w)) (Preserves x a b (.one .fst w)) ∧
    Judges Γ (.one .snd (.one .snd w)) (onTotal x a b (.one .fst w)) :=
  ⟨hw.fst,(read hw).fst,Categories.tailTyped (read hw)⟩

theorem path (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a (x.fn (.univ 0))) (hb : Judges Γ b (x.fn (.univ 0)))
    (hw : Judges Γ w (maps x a b)) :
    ∃ p, Judges Γ p (.two .ident a b) :=
  FamilyPaths.paths (by decide) hx ha hb hw.fst (preserves hw).2.2

end RSTT.FlatParameters.Derivation.GlueSquares
