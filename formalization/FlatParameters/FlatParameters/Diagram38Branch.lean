import FlatParameters.Diagram38Glue

/-! Abstract over the flat record once. The resulting open witness
can be used at every flat argument, including under substitution. -/
namespace RSTT.FlatParameters.Derivation.Diagram38.Reverse
open TT LICS.Mode
open RelativeGluing (Product Glue productTyped glueTyped sub_Product sub_Glue)
open Categories (four names)
open GluingHorn.LocalCut (localUnary)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000
variable {Γ Δ : Env} {x q c a p z : Expr}

def Branch (Γ : Env) (x z : Expr) :=
  Judges ((Γ.snoc flat (target x)).lock flat) z (named (x.wk 0) (.var 0))

def functor (x z : Expr) :=
  FlatPi.lam (target x) (.one .introFlat (.one .fst z))
def signature (x : Expr) :=
  (Expr.one .flat (target x)).fn (.one .flat ((Product x).fn TT.cat))

theorem wk_target (x : Expr) : (target x).wk 0 = target (x.wk 0) := by
  simp only [wk_subst,sub_target]

theorem variableQ (Γ : Env) (x : Expr) :
    Judges ((Γ.snoc flat (target x)).lock flat) (.var 0) (target (x.wk 0)) := by
  rw [← wk_target]
  exact .top (bottom _)

theorem construct (hx : Judges (Γ.lock flat) x (.univ 1))
    (hc : Judges (Γ.lock flat) c (localUnary 0)) : ∃ z, Branch Γ x z := by
  have d := hc.wkLock (target x) flat
  rw [show (localUnary 0).wk 0 = localUnary 0 by decide +kernel] at d
  exact nameAt (hx.wkLock (target x) flat) (variableQ Γ x) d

theorem functorTyped (hx : Judges (Γ.lock flat) x (.univ 1))
    (hz : Branch Γ x z) : Judges Γ (functor x z) (signature x) := by
  have t := targetTyped hx
  have a := Judges.flat ((productTyped hx).fn (Categories.categoryTyped _))
  refine Descent.onPoints t (a.wk (.one .flat (target x))) ?_
  rw [branch_wk]
  have i : Judges ((Γ.snoc flat (target x)).lock flat) (.one .fst z)
      ((Product (x.wk 0)).fn TT.cat) := Judges.fst hz
  have e : ((Product x).fn TT.cat).wk 0 = (Product (x.wk 0)).fn TT.cat := by
    simp only [wk_subst,sub_fn,sub_Product,constSub _ (Categories.categoryTyped .empty)]
  rw [Expr.wk,e]
  exact .introFlat i

theorem substitute {s : Sub} (hz : Branch Γ x z) (hs : SubOK Γ Δ s) :
    Branch Δ (sub s x) (sub (lift s) z) := by
  have h := Judges.replace hz (SubOK.lock (μ:=flat) (SubOK.under (μ:=flat) (b:=target x) hs))
  rw [sub_named,sub_wk,sub_target] at h
  exact h

theorem sub_functor (s : Sub) (x z : Expr) :
    sub s (functor x z) = functor (sub s x) (sub (lift s) z) := by
  simp only [functor,FlatPi.sub_lam,sub_target,sub]

theorem evaluateAt (hz : Branch Γ x z) (hq : Judges (Γ.lock flat) q (target x)) :
    Judges (Γ.lock flat) (Expr.subst 0 q z) (named x q) := by
  have h := Judges.replace hz (SubOK.lock (μ:=flat) (SubOK.single hq))
  rw [sub_named,sub_replace,sub_replace,Expr.sub_wk] at h
  exact h

theorem beta (x z q : Expr) :
    Conv (FlatPi.app (functor x z) q) (.one .introFlat (.one .fst (Expr.subst 0 q z))) :=
  FlatPi.beta _ _ _

end RSTT.FlatParameters.Derivation.Diagram38.Reverse
