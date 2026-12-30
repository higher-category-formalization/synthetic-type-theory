import FlatParameters.LimitProduct

/-! Parameterwise equivalence on dependent sections implies equivalence on their product. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Limits
open Script Sorting

def prodRight (n : Nat) := lam (extType n) fun ext =>
  lines n lam fun a b j x u k =>
    let p := allRows b x u
    lam (rows a (along a j p)) fun w =>
      let r := app (pull a b j p) (app (undo a b j x u k) w)
      app (toExt ext a (along a j p) r w) (lam a fun t =>
        app (toExt ext x (lam x fun i => bin u i (app j t)) (app r t) (app w t)) (lam x fun i =>
          let d := app u i
          let y := column a w i
          let f := pull a b j d
          let v := app k i
          let z := app f (inverse v y)
          app (app (happly n a (along a j d) z y) (counit v y)) t))
def prodRightInputs (n : Nat) := arr (extType n) (prodRightType n)

def prodBody (n : Nat) := lam (prodLeftType n) fun l => lam (prodRightType n) fun r =>
  lam (qinvType n) fun q => lines n lam fun a b j x u k =>
    let p := allRows b x u
    let law := fun op => app (lift op a b j x u) k
    bin (bin (bin q (rows b p) (rows a (along a j p))) (pull a b j p) (undo a b j x u k))
      (law l) (law r)
def prodInputs (n : Nat) :=
  arr (prodLeftType n) (arr (prodRightType n) (arr (qinvType n) (prodType n)))
theorem prodRightTyped : Every .empty (prodRight 0).read (prodRightInputs 0).read :=
  verified (t := prodRight 0) (a := prodRightInputs 0) 80 (by unfold derivable; decide +kernel)

theorem prodBodyTyped : Every .empty (prodBody 0).read (prodInputs 0).read :=
  verified (t := prodBody 0) (a := prodInputs 0) 80 (by unfold derivable; decide +kernel)


def product := bin (prodBody 0) prodLeftProof (app (prodRight 0) extProof)
theorem productTyped : Every .empty product.read (arr (qinvType 0) (prodType 0)).read :=
  (prodBodyTyped.app productLeftTyped).app (prodRightTyped.app funext)

def combine := Expr.two .app (shift 0 product.read) (qinvRule 0).read
theorem combineTyped (Γ : Env) : Judges Γ combine (prodType 0).read := by
  have h : Judges Γ (shift 0 product.read) ((qinvType 0).read.fn (prodType 0).read) :=
    productTyped.closed 0 Γ
  exact h.applyFn (qinv Γ 0)
end Limits
end RSTT.FlatParameters.Derivation
