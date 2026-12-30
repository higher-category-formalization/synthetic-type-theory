import FlatParameters.TestSpace

/-! At a triple (t,u,v), evaluation of the path between the two
projections gives u = v. Only the section space at this particular
flat index map needs to be a proposition. -/
namespace RSTT.FlatParameters.Test
open TT LICS.Mode
variable {Γ : Env} {x y p c t u v : Expr} {i j : Nat}

def sectionPath (i j : Nat) (y p c : Expr) :=
  let s := sections y p
  let f := first y p
  let g := second y p
  let r := evaluate c (.one .introFlat f) (.one .introFlat g)
  Expr.one .out (.two .app (pathMap (max i j) s f g) r)

def evaluator (y p t u v : Expr) :=
  Expr.bind .lam (sections y p) (.two .app (.var 0) ((triple y p t u v).wk 0))

def atTriple (i j : Nat) (y p c t u v : Expr) :=
  Expr.two .ap (evaluator y p t u v) (sectionPath i j y p c)

def inFiber (i j : Nat) (y p c t : Expr) :=
  let a := Expr.two .app p t
  Expr.bind .lam a (.bind .lam (a.wk 0)
    (atTriple i j (shift2 y) (shift2 p) (shift2 c) (shift2 t) (.var 1) (.var 0)))

def result (i j : Nat) (y p c : Expr) :=
  Expr.bind .lam y (inFiber i j (y.wk 0) (p.wk 0) (c.wk 0) (.var 0))

theorem evaluateBeta (y p t u v f : Expr) :
    Conv (.two .app (evaluator y p t u v) f) (.two .app f (triple y p t u v)) := by
  apply Conv.trans .beta
  rw [Expr.subst, Expr.sub_wk]; exact .refl _

theorem firstBeta (y p t u v : Expr) :
    Conv (.two .app (evaluator y p t u v) (first y p)) u :=
  .trans (evaluateBeta _ _ _ _ _ _) (.trans .beta (.trans (.one .snd) .fst))

theorem secondBeta (y p t u v : Expr) :
    Conv (.two .app (evaluator y p t u v) (second y p)) v :=
  .trans (evaluateBeta _ _ _ _ _ _) (.trans .beta (.trans (.one .snd) .snd))

theorem evaluatorTyped (hy : Judges Γ y (.univ i)) (hp : Judges Γ p (y.fn (.univ j)))
    (ht : Judges Γ t y) (hu : Judges Γ u (.two .app p t)) (hv : Judges Γ v (.two .app p t)) :
    Judges Γ (evaluator y p t u v) ((sections y p).fn (.two .app p t)) := by
  let s := sections y p
  have h := Judges.here (Γ:=Γ) (a:=sections y p)
  unfold sections at h
  rw [Display.wk_sections] at h
  have k := (tripleTyped hy hp ht hu hv).wk s
  have e := Display.sectionAt h k
  have b : Conv (.two .app ((index y p).wk 0) ((triple y p t u v).wk 0)) (t.wk 0) :=
    convWk (Display.pointBeta _ _ _ _)
  exact .lam (sectionsTyped hy hp)
    (e.conv ((hp.applyFn ht).wk s) (.two (.refl _) b))

theorem wkTest (hc : Judges Γ c (test y p)) (a : Expr) :
    Judges (Γ.bind a) (c.wk 0) (test (y.wk 0) (p.wk 0)) := by
  rw [← wk_test]
  exact hc.wk a

section
variable (hy : Judges (Γ.lock flat) y (.univ i)) (hp : Judges (Γ.lock flat) p (y.fn (.univ j)))
    (hc : Judges Γ c (test y p))
include hy hp

theorem testTyped : Judges Γ (test y p) (.univ (max i j)) :=
  propTyped (.flat (sectionsTyped hy hp))

include hc

theorem sectionPathTyped :
    Judges Γ (sectionPath i j y p c) (.two .ident (first y p) (second y p)) := by
  have f := firstTyped hy hp
  have g := secondTyped hy hp
  exact unboxPath (sectionsTyped hy hp) f g (applyProp hc (.introFlat f) (.introFlat g))

theorem atTripleTyped (ht : Judges Γ t y)
    (hu : Judges Γ u (.two .app p t)) (hv : Judges Γ v (.two .app p t)) :
    Judges Γ (atTriple i j y p c t u v) (.two .ident u v) := by
  have g := evaluatorTyped hy.fromLock hp.fromLock ht hu hv
  have h := g.ap (firstTyped hy hp).fromLock (secondTyped hy hp).fromLock (sectionPathTyped hy hp hc)
  exact h.conv (.ident (hp.fromLock.applyFn ht) hu hv)
    (.two (firstBeta _ _ _ _ _) (secondBeta _ _ _ _ _))

theorem inFiberTyped (ht : Judges Γ t y) :
    Judges Γ (inFiber i j y p c t) (prop (.two .app p t)) := by
  let a := Expr.two .app p t
  have h := hp.fromLock.applyFn ht
  have k := atTripleTyped ((hy.wkLock a).wkLock (a.wk 0))
    ((hp.lockFn a).lockFn (a.wk 0)) (wkTest (wkTest hc a) (a.wk 0))
    ((ht.wk a).wk (a.wk 0)) ((Judges.here (a:=a)).wk (a.wk 0)) (Judges.here (a:=a.wk 0))
  exact .lam h (.lam (h.wk a) k)

theorem resultTyped : Judges Γ (result i j y p c) (pointwise y p) :=
  .lam hy.fromLock (inFiberTyped (hy.wkLock y) (hp.lockFn y) (wkTest hc y) .here)

end
end RSTT.FlatParameters.Test
