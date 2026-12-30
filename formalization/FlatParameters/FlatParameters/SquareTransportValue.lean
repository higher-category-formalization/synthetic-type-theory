import FlatParameters.SquareTransportOpen

/-! The endpoint of an open choice is typed without imposing judgmental start or end laws. -/
namespace RSTT.FlatParameters.Derivation.SquareTransport
open TT
open LICS.Mode
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

variable {Γ : Env} {x a w t u z : Expr}
def start := Expr.basic .lo
def finish := Expr.basic .hi
def endpoint (w t z : Expr) := Expr.two .app (.one .fst (evaluate w t z)) finish
theorem sub_endpoint (s : Sub) (w t z : Expr) :
    sub s (endpoint w t z) = endpoint (sub s w) (sub s t) (sub s z) := by
  simp only [endpoint,evaluate,sub,finish]

theorem localTyped (ha : Judges Γ a (Expr.univ 0).power) :
    Judges Γ (Expr.subst 0 a TT.localTest) (.univ 0) := by
  have t : Judges (Γ.bind (Expr.univ 0).power) TT.localTest (.univ 0) :=
    ofOld TT.localDef (Extends.empty.bind _)
  exact t.inst ha

theorem chosenTyped (ha : Judges Γ a (Expr.univ 0).power)
    (hu : Judges Γ u (Expr.subst 0 a TT.localTest)) (hz : Judges Γ z (.two .app a start)) :
    Judges Γ (.two .app (.one .fst (.two .app u z)) finish) (.two .app a finish) := by
  let e := (Expr.univ 0).power
  let D := (Env.empty.bind e).bind TT.localTest
  let F := Expr.two .app (.var 1) start
  have t : Judges (D.bind F)
      (.two .app (.one .fst (.two .app (.var 1) (.var 0))) finish)
      (.two .app (.var 2) finish) :=
    ofOld (g:=[F,TT.localTest,e]) (TT.checked 140 (by decide +kernel))
      (Extends.bind (Extends.bind (Extends.empty.bind _) _) _)
  let r := replaceAt 0 a
  let s := Transpose.add r u
  have h : SubOK (D.bind F) Γ (Transpose.add s z) := by
    unfold D s
    refine @Transpose.extend _ _ _ _ .plain _ ?_ hz
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by rw [show r = replaceAt 0 a from rfl,sub_replace]; exact hu)
    rw [show r = Transpose.add Expr.var a by funext n; cases n <;> rfl]
    refine @Transpose.extend _ _ _ _ .plain _ ?_ ha
    intro i v ρ b
    cases b.1
  exact t.replace h

theorem endpointTyped (ha : Judges Γ a (x.fn (.univ 0)))
    (hw : Judges Γ w (Categories.coherent x a)) (ht : Judges Γ t x.power)
    (hz : Judges Γ z (.two .app a (.two .app t start))) :
    Judges Γ (endpoint w t z) (.two .app a (.two .app t finish)) := by
  have e := Display.sectionAt (x:=x.power) (p:=Categories.lifts) (h:=powMap x a) hw ht
  have k := Judges.after (.basic .interval) ha ht
  have h := e.conv (localTyped k) (.trans (.two (.refl _) (powBeta _ _ _)) .beta)
  have s := hz.conv (k.applyFn (.basic .lo)) (afterBeta _ _ _ _).symm
  exact (chosenTyped k h s).conv (ha.applyFn (ht.applyFn (.basic .hi))) (afterBeta _ _ _ _)

theorem endpointMap (ha : Judges Γ a (x.fn (.univ 0)))
    (hw : Judges Γ w (Categories.coherent x a)) (ht : Judges Γ t x.power) :
    Judges Γ (.bind .lam (.two .app a (.two .app t start)) (endpoint (w.wk 0) (t.wk 0) (.var 0)))
      ((Expr.two .app a (.two .app t start)).fn (.two .app a (.two .app t finish))) := by
  let d := Expr.two .app a (.two .app t start)
  have k := hw.wk d
  rw [wk_subst (Categories.coherent _ _),Glue36.Applied.subCoherent,← wk_subst,← wk_subst] at k
  exact .lam (ha.applyFn (ht.applyFn (.basic .lo)))
    (endpointTyped (ha.wkFn d) k (ht.wkFn d) .here)
end RSTT.FlatParameters.Derivation.SquareTransport
