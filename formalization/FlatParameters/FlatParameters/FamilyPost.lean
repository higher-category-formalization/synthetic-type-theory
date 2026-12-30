import FlatParameters.FamilyIdentification
import FlatParameters.CubeFamily

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace FamilyPaths
open TotalContraction
open RelativeGluing (Map sub_Map)
open GlueLift (arrows applyGraph atBase atTarget)




open Detection (embedding sub_embedding)

def powerStep (x a b f : Expr) :=
  (embedding a b f).fn (embedding (x.fn a) (x.fn b) (FlatParameters.post x a f))
def atArrow (x a b : Expr) := Expr.bind .pi (a.fn b)
  (powerStep (x.wk 0) (a.wk 0) (b.wk 0) (.var 0))
def atDomain (x a : Expr) := Expr.bind .pi (.univ 1) (atArrow (x.wk 0) (a.wk 0) (.var 0))
def atBaseType (x : Expr) := Expr.bind .pi (.univ 1) (atDomain (x.wk 0) (.var 0))

theorem sub_step (s : Sub) (x a b f : Expr) :
    sub s (powerStep x a b f) = powerStep (sub s x) (sub s a) (sub s b) (sub s f) := by
  simp only [powerStep,sub_embedding,sub_fn,sub_post]
theorem sub_arrow (s : Sub) (x a b : Expr) :
    sub s (atArrow x a b) = atArrow (sub s x) (sub s a) (sub s b) := by
  simp only [atArrow,sub,sub_fn,sub_step,sub_wk]; rfl
theorem sub_domain (s : Sub) (x a : Expr) :
    sub s (atDomain x a) = atDomain (sub s x) (sub s a) := by
  simp only [atDomain,sub,sub_arrow,sub_wk]; rfl
theorem sub_base (s : Sub) (x : Expr) :
    sub s (atBaseType x) = atBaseType (sub s x) := by
  simp only [atBaseType,sub,sub_domain,sub_wk]; rfl

open SmallPower in
theorem ordinaryTyped (Γ : Env) : Judges Γ SmallPower.ordinary SmallPower.standard.read := by
  have ind : Judges Γ (shift 1 (indEquiv 0).read) (indEquivType 1).read :=
    indEquivTyped.closed 1 Γ
  have s : Judges Γ hereTerm.read (Expr.fn (indEquivType 1).read hereRule.read) :=
    hereChecked.closed 0 Γ
  have b : Judges Γ standardTerm.read (Expr.fn (sectionType 1).read
      ((extType 1).read.fn (hereRule.read.fn standard.read))) := standardChecked.closed 0 Γ
  exact ((b.applyFn (sectionTyped Γ 1)).applyFn (functionExtensionality Γ 1)).applyFn (s.applyFn ind)

def powerRule (n : Nat) := if n = 0 then SmallPower.proof else SmallPower.ordinary
theorem powerTyped (Γ : Env) (n : Nat) (hn : n ≤ 1) :
    Judges Γ (powerRule n) (.bind .pi (.univ n) (atBaseType (.var 0))) := by
  have h : n = 0 ∨ n = 1 := by omega
  rcases h with rfl|rfl
  · exact SmallPower.proofTyped Γ
  · exact ordinaryTyped Γ

def applyPower (n : Nat) (x a b f e : Expr) :=
  evaluate (evaluate (.two .app (powerRule n) x) a b) f e
theorem postEmbedding {Γ : Env} {n : Nat} {x a b f e : Expr} (hn : n ≤ 1)
    (hx : Judges Γ x (.univ n)) (ha : Judges Γ a (.univ 1)) (hb : Judges Γ b (.univ 1))
    (hf : Judges Γ f (a.fn b)) (he : Judges Γ e (embedding a b f)) :
    Judges Γ (applyPower n x a b f e) (embedding (x.fn a) (x.fn b) (FlatParameters.post x a f)) := by
  have t := (powerTyped Γ n hn).app hx
  rw [← sub_replace,sub_base] at t
  change Judges Γ _ (atBaseType x) at t
  have u := t.app ha
  rw [← sub_replace,sub_domain,sub_replace,Expr.sub_wk] at u
  change Judges Γ _ (atDomain x a) at u
  have v := u.app hb
  rw [← sub_replace,sub_arrow,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk] at v
  change Judges Γ _ (atArrow x a b) at v
  have w := v.app hf
  rw [← sub_replace,sub_step,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk,
    sub_replace,Expr.sub_wk] at w
  exact w.applyFn he

end FamilyPaths
end RSTT.FlatParameters.Derivation
