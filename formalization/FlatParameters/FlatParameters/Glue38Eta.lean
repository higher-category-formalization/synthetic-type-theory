import FlatParameters.Diagram38Typing

/-! Read and reassemble the dependent pair of endpoint types and its arrow. A double dependent elimination and internal function extensionality give the path of entire diagrams. -/
namespace RSTT.FlatParameters.Derivation
open TT
open RelativeGluing (Product Map Glue sub_Map sub_Product sub_Glue productTyped)
set_option maxRecDepth 33000
set_option maxHeartbeats 4200000
set_option pp.maxSteps 1000
namespace Diagram38
namespace Expansion
open Script
def fields (a : Script) := sig (U 0) fun b => arr a b
def records := sig (U 0) fields
def build (a b f : Script) := pair records a (pair (fields a) b f)
def reconstruct (z : Script) := build (fst z) (fst (snd z)) (snd (snd z))
def single := piT records fun z => path (reconstruct z) z
def singleProof := lam records fun z =>
  let m := fun q => path (reconstruct q) q
  split z (lam records m) (lam (U 0) fun a => lam (fields a) fun v =>
    split v (lam (fields a) fun u => m (pair records a u))
      (lam (U 0) fun b => lam (arr a b) fun f => refl (build a b f)))
theorem singleChecked : Every .empty singleProof.read single.read :=
  verified (t:=singleProof) (a:=single) 100 (by unfold derivable; decide +kernel)
def expanded (x r : Script) := lam x fun u =>
  let axis := fun k => lam x fun j => k (app r j)
  build (app (axis fst) u) (app (axis (fun t => fst (snd t))) u)
    (app (axis (fun t => snd (snd t))) u)
def statement := piT (U 1) fun x => piT (arr x records) fun r => path (expanded x r) r
def proof := lam (extType 1) fun ext => lam single fun e =>
  lam (U 1) fun x => lam (arr x records) fun r =>
    let h := app (app ext x) (lam x fun _ => records)
    app (app (app h (expanded x r)) r) (lam x fun u => app e (app r u))
def expected := arr (extType 1) (arr single statement)
theorem checked : Every .empty proof.read expected.read :=
  verified (t:=proof) (a:=expected) 120 (by unfold derivable; decide +kernel)
def op := evaluate proof.read (Derivation.shift 1 extProof.read) singleProof.read
theorem typed (Γ : Env) : Judges Γ op statement.read :=
  ((checked.closed 0 Γ).app (functionExtensionality Γ 1)).app (singleChecked.closed 0 Γ)
end Expansion

def expanded (x r : Expr) := R x (source x r) (dest x r) (arrow x r)
def eta (x r : Expr) := evaluate Expansion.op x r
def etaType (x : Expr) :=
  Expr.bind .pi (x.fn arrowType) (.two .ident (expanded (x.wk 0) (.var 0)) (.var 0))
theorem sub_expanded (s : Sub) (x r : Expr) :
    sub s (expanded x r) = expanded (sub s x) (sub s r) := by
  rw [expanded,sub_R,sub_source,sub_dest,sub_arrow]
  rfl
theorem sub_etaType (s : Sub) (x : Expr) : sub s (etaType x) = etaType (sub s x) := by
  simp only [etaType,sub,sub_fn,sub_expanded,sub_wk]
  rfl
theorem etaTyped {Γ : Env} {x r : Expr} (hx : Judges Γ x (.univ 1))
    (hr : Judges Γ r (x.fn arrowType)) :
    Judges Γ (eta x r) (.two .ident (R x (source x r) (dest x r) (arrow x r)) r) := by
  have u : Judges Γ Expansion.op (.bind .pi (.univ 1) (etaType (.var 0))) :=
    Expansion.typed Γ
  have h := u.app hx
  rw [← sub_replace,sub_etaType] at h
  change Judges Γ _ (etaType x) at h
  have q := h.app hr
  rw [← sub_replace,sub,sub_expanded,sub_replace,Expr.sub_wk] at q
  exact q
end Diagram38

end RSTT.FlatParameters.Derivation
