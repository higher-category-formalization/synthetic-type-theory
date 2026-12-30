import FlatParameters.EdgeInnerTransfer

/-! The fixed bottom condition reduces the union of two faces to the right face. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition.Inner
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (orth rows slice)
open MarkDistribution (mark)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000


open GluingHorn (factors predProp orthogonal mereEither)
def union (t r q : Form) := lam t fun i => either (app r i) (app q i)
def unionRule := factors all fun t r q d =>
  all (rows t d) fun z => arr (predProp t r) (arr (predProp t q)
    (arr (orthogonal t (union t r q) d) (orthogonal t r (fixed t q d z))))
def unionBody := lam (introType 0) fun intro => lam mereEither fun prop =>
  lam localRule fun loc => lam fixRule fun fix => lam restrictRule fun transfer =>
  factors lam fun t r q d => lam (rows t d) fun z =>
  lam (predProp t r) fun m => lam (predProp t q) fun n =>
  lam (orthogonal t (union t r q) d) fun e =>
    let h := union t r q
    let j := lam t fun i => fst (two intro (app r i) (app q i))
    let k := lam t fun i => snd (two intro (app r i) (app q i))
    let a := lam t fun i => two prop (app r i) (app q i)
    let l := lam t fun i => six loc (app r i) (app q i) (app d i) (app z i) (app m i) (app n i)
    let w := two (six fix t h q d z a) k e
    three (six transfer t h r (fixed t q d z) a m) j l w
def unionArgs := arr (introType 0) (arr mereEither (arr localRule (arr fixRule
  (arr restrictRule unionRule))))

theorem unionChecked : Every .empty (unionBody 0) (unionArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def unionOp := Expr.two .app (evaluate (evaluate (unionBody 0) (introOp 0) GluingHorn.propEither)
  localOp fixOp) restrictOp
theorem unionTyped (Γ : Env) : Judges Γ unionOp (unionRule 0) := by
  have k : Judges Γ (unionBody 0) (unionArgs 0) := unionChecked.closed 0 Γ
  have a := (k.app (introTyped Γ 0)).app (GluingHorn.propEitherTyped Γ)
  exact ((a.app (localTyped Γ)).app (fixTyped Γ)).app (restrictTyped Γ)

end RSTT.FlatParameters.Derivation.EdgeComposition.Inner
