import FlatParameters.TriangleAssemblyMap

namespace RSTT.FlatParameters.Derivation.TriangleAssembly
open TT
set_option maxRecDepth 35000
set_option maxHeartbeats 5900000
set_option pp.maxSteps 1000

open RelativeGluing (Map Product Glue productTyped glueTyped)
open Triangle39 (base square pull back baseTyped squareTyped pullTyped backTyped)
open GlueSquares (low high through output maps)
open Glue36.Applied (atAxisTyped alphaTyped choices choicesTyped)
open Categories (four coherent)
open GlueLift (Preserves)
open MarkedRows (pulled pulledTyped)
open TotalContraction (onTotal Detects)
open GluingHorn.LocalCut (localUnary)
variable {Γ : Env} {x a b c d f g h k l m n p r t u v w y e : Expr}
variable {i j o z : Expr}

open GlueSquares (cond sub_cond)
open TotalContraction (wkMap)
open RelativeGluing (mapping)
def atValue (a f g h k z : Expr) :=
  cond (.two .app a z) (.two .app f z) (.two .app g z) (.two .app h z) (.two .app k z)
def required (a f g h k : Expr) := atValue (a.wk 0) (f.wk 0) (g.wk 0) (h.wk 0) (k.wk 0) (.var 0)
theorem conditionTyped (ha : Judges Γ a (.univ 0)) (hd : Judges Γ d (.univ 0))
    (hf : Judges Γ f (a.fn b)) (hg : Judges Γ g (c.fn d))
    (hh : Judges Γ h (a.fn c)) (hk : Judges Γ k (b.fn d)) :
    Judges Γ (cond a f g h k) (.univ 0) :=
  .pi ha (.ident (hd.wk a) ((hk.wkFn a).applyFn ((hf.wkFn a).applyFn .here))
    ((hg.wkFn a).applyFn ((hh.wkFn a).applyFn .here)))
theorem at_sub (a f g h k z : Expr) :
    Expr.subst 0 z (required a f g h k) = atValue a f g h k z := by
  rw [required,atValue,← sub_replace,sub_cond]
  simp only [sub_replace,Expr.subst,Expr.sub_wk]; rfl

variable (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a ((Product x).fn (.univ 0)))
    (hd : Judges Γ d ((Product x).fn (.univ 0)))
    (hf : Judges Γ f (Map (Product x) a b)) (hg : Judges Γ g (Map (Product x) c d))
    (hh : Judges Γ h (Map (Product x) a c)) (hk : Judges Γ k (Map (Product x) b d))
include hx ha hd hf hg hh hk

theorem fromPair (hz : Judges Γ z (Product x))
    (hp : Judges Γ p (atValue a f g h k (repack (Product x) z))) :
    ∃ q, Judges Γ q (atValue a f g h k z) := by
  have y := productTyped hx
  have e := repackPathTyped hx (Judges.basic .interval) hz
  have r : Judges (Γ.bind (Product x)) (required a f g h k) (.univ 0) :=
    conditionTyped (Display.evalTyped ha) (Display.evalTyped hd)
      (mapping (wkMap hf _) .here) (mapping (wkMap hg _) .here)
      (mapping (wkMap hh _) .here) (mapping (wkMap hk _) .here)
  rw [← at_sub]
  exact ⟨_,y.transport (repackTyped y hz) r (by rw [at_sub]; exact hp) hz e⟩

theorem onPairs
    (hp : ∃ p, Judges (Γ.bind (Product x)) p
       (atValue (a.wk 0) (f.wk 0) (g.wk 0) (h.wk 0) (k.wk 0)
         (repack (Product (x.wk 0)) (.var 0)))) :
    ∃ t, Judges Γ t (GlueSquares.commutes (Product x) a f g h k) := by
  let y := Product x
  obtain ⟨_,p⟩ := hp
  have j := ha.wkFn y
  have l := hd.wkFn y
  have m := wkMap hf y
  have n := wkMap hg y
  have r := wkMap hh y
  have t := wkMap hk y
  have z := Judges.here (Γ:=Γ) (a:=Product x)
  have e : y.wk 0 = Product (x.wk 0) := by simp only [y,wk_subst,RelativeGluing.sub_Product]
  rw [e] at j l m n r t z
  obtain ⟨_,b⟩ := fromPair (hx.wk y) j l m n r t z p
  exact ⟨_,.lam (productTyped hx) b⟩

end RSTT.FlatParameters.Derivation.TriangleAssembly
