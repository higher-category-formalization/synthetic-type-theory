import FlatParameters.SubtypeCriterion

/-! Lifting paths along a display with propositional fibers. -/

namespace RSTT.FlatParameters.Derivation.LiftPath
open TT Script
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

def unique (x p : Script) := piT x fun i =>
  piT (app p i) fun a => piT (app p i) (path a)

def lift (x p h u v : Script) :=
  let z := sig x (app p)
  let goal := fun a b => arr (path (fst a) (fst b)) (path a b)
  let branch := fun i a j b =>
    let into := fun k => piT (app p k) fun w => path (pair z i a) (pair z k w)
    let atI := lam (app p i) fun w =>
      ap (lam (app p i) (pair z i)) (app (app (app h i) a) w)
    lam (path i j) fun q =>
      app (asT (elim 0 x i (lam x fun k => lam (path i k) fun _ => into k)
        atI j q) (into j)) b
  split u (lam z fun a => goal a v)
    (lam x fun i => lam (app p i) fun a =>
      split v (lam z (goal (pair z i a)))
        (lam x fun j => lam (app p j) (branch i a j)))

def proof := lam (U 0) fun x => lam (arr x (U 0)) fun p =>
  let z := sig x (app p)
  lam (unique x p) fun h => lam z fun u => lam z (lift x p h u)

def spec (n : Nat) := piT (U n) fun x => piT (arr x (U n)) fun p =>
  let z := sig x (app p)
  arr (unique x p) (piT z fun u => piT z fun v =>
    arr (path (fst u) (fst v)) (path u v))

theorem checked : Every .empty proof.read (spec 0).read :=
  verified (t := proof) (a := spec 0) 80 (by unfold derivable; decide +kernel)

end RSTT.FlatParameters.Derivation.LiftPath

namespace RSTT.FlatParameters.Directed
open TT Derivation Categories
set_option maxRecDepth 24000
set_option maxHeartbeats 2100000

def pathBuilder := evaluate (shift 1 LiftPath.proof.read) U fields

def principle (a : Expr) := Expr.bind .pi a (.bind .pi (a.wk 0)
  ((Expr.two .ident (.one .fst (.var 1)) (.one .fst (.var 0))).fn
   (.two .ident (.var 1) (.var 0))))

theorem builderTyped (Γ : Env) :
    Judges Γ pathBuilder ((Test.pointwise U fields).fn (principle (Display.total U fields))) := by
  have e : Judges Γ (shift 1 LiftPath.proof.read) (LiftPath.spec 1).read :=
    LiftPath.checked.closed 1 Γ
  exact (e.app (.typeU 0)).app (fieldsTyped Γ)

theorem pathRule (Γ : Env) :
    Judges Γ pathBuilder (SubtypeTest.subobject.fn (principle TT.cat)) := by
  have a := categoryTyped Γ
  have p : Judges Γ (principle TT.cat) (.univ 1) := by
    have x : Judges (Γ.bind TT.cat) (.var 0) TT.cat := by
      have k := Judges.here (Γ:=Γ) (a:=TT.cat)
      rw [Expr.constant_wk TT.cat_typed.scope] at k
      exact k
    have y := x.wk TT.cat
    rw [Expr.constant_wk TT.cat_typed.scope] at y
    have z : Judges ((Γ.bind TT.cat).bind TT.cat) (.var 0) TT.cat := by
      have k := Judges.here (Γ:=Γ.bind TT.cat) (a:=TT.cat)
      rw [Expr.constant_wk TT.cat_typed.scope] at k
      exact k
    rw [principle,Expr.constant_wk TT.cat_typed.scope]
    exact .pi (i:=1) (j:=1) a (.pi (i:=1) (j:=1) (categoryTyped _)
      (Judges.fn (i:=1) (j:=1) (.ident (.typeU 0) (.fst y) (.fst z))
        (.ident (categoryTyped _) y z)))
  exact (builderTyped Γ).conv ((SubtypeTest.subobjectTyped Γ).fn p)
    (.bind SubtypeTest.toRaw (convWk (.bind codeConversion
      (.bind (convWk codeConversion) (.refl _)))))

variable {Γ : Env} {h u v q : Expr}

def path (h u v q : Expr) := Expr.two .app (evaluate (.two .app pathBuilder h) u v) q

theorem pathTyped (hh : Judges Γ h SubtypeTest.subobject) (hu : Judges Γ u TT.cat)
    (hv : Judges Γ v TT.cat) (hq : Judges Γ q (.two .ident (.one .fst u) (.one .fst v))) :
    Judges Γ (path h u v q) (.two .ident u v) := by
  have t := ((pathRule Γ).applyFn hh).app hu
  rw [Expr.subst,Expr.sub_wk,← sub_replace,sub_fn] at t
  have k := t.app hv
  change Judges _ _ (Expr.subst 0 v
    ((Expr.two .ident (.one .fst (u.wk 0)) (.one .fst (.var 0))).fn
       (.two .ident (u.wk 0) (.var 0)))) at k
  rw [← sub_replace,sub_fn] at k
  simp only [sub_replace,Expr.subst,Expr.sub_wk] at k
  exact k.applyFn hq

end RSTT.FlatParameters.Directed
