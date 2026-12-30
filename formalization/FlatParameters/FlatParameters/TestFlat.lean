import FlatParameters.TestClosure

/-! Two dependent flat eliminations reduce the assertion for ♭A to
a boxed path in A. Axiom 3 supplies its inverse image. -/
namespace RSTT.FlatParameters.Test
open TT LICS.Mode
variable {Γ : Env} {a c x u v : Expr} {i : Nat}

def endAt (a u : Expr) :=
  Expr.bind .pi (.one .flat a) (.two .ident (u.wk 0) (.var 0))

def flatAt (c x v : Expr) :=
  let y := Expr.var 0
  Expr.bind .letFlat v (inverseTerm (.two .flatId (x.wk 0) y)
    (.one .introFlat (evaluate (c.wk 0) (x.wk 0) y)))

def flatEnd (a c x : Expr) :=
  Expr.bind .lam (.one .flat a) (flatAt (c.wk 0) (x.wk 0) (.var 0))

def flatAtFirst (a c u : Expr) :=
  Expr.bind .letFlat u (flatEnd (a.wk 0) (c.wk 0) (.var 0))

def flatProof (a c : Expr) :=
  Expr.bind .lam (.one .flat a) (flatAtFirst (a.wk 0) (c.wk 0) (.var 0))

theorem sub_endAt (s : Sub) (a u : Expr) :
    sub s (endAt a u) = endAt (sub s a) (sub s u) := by
  simp only [endAt, sub, sub_wk]; rfl

theorem lockProp (hc : Judges (Γ.lock flat) c (prop a)) (w : Expr) (μ : Mode := plain) :
    Judges ((Γ.snoc μ w).lock flat) (c.wk 0) (prop (a.wk 0)) := by
  rw [← wk_prop]
  exact hc.wkLock w μ

section
variable (ha : Judges (Γ.lock flat) a (.univ i)) (hc : Judges (Γ.lock flat) c (prop a))
include ha

theorem endAtTyped (hu : Judges Γ u (.one .flat a)) :
    Judges Γ (endAt a u) (.univ i) := by
  let t := Expr.one .flat a
  have k := Judges.pi (.flat ha)
    (.ident ((Judges.flat ha).wk t) (hu.wk t) (Judges.here (a:=t)))
  rw [Nat.max_self] at k
  exact k

include hc
theorem flatAtTyped (hx : Judges (Γ.lock flat) x a) (hv : Judges Γ v (.one .flat a)) :
    Judges Γ (flatAt c x v) (.two .ident (.one .introFlat x) v) := by
  let w := Expr.one .flat a
  have m := Judges.ident ((Judges.flat ha).wk w) ((Judges.introFlat hx).wk w)
    (Judges.here (a:=w))
  have z : Judges ((Γ.snoc flat a).lock flat) (.var 0) (a.wk 0) := Judges.top (bottom _)
  have q := boxPath (ha.wkLock a flat) (hx.wkLock a flat) z
    (applyProp (lockProp hc a flat) (hx.wkLock a flat) z)
  have d := Judges.letFlat (LICS.Mode.refl plain) ha m (t:=inverseTerm
    (.two .flatId (x.wk 0) (.var 0)) (.one .introFlat (evaluate (c.wk 0) (x.wk 0) (.var 0))))
    (by rw [branch, sub, ← branch, branch_wk]; exact q) hv
  rw [Expr.subst, Expr.sub_wk] at d
  exact d

theorem flatEndTyped (hx : Judges (Γ.lock flat) x a) :
    Judges Γ (flatEnd a c x) (endAt a (.one .introFlat x)) := by
  let w := Expr.one .flat a
  exact .lam (.flat ha) (flatAtTyped (ha.wkLock w) (lockProp hc w) (hx.wkLock w) .here)

theorem flatAtFirstTyped (hu : Judges Γ u (.one .flat a)) :
    Judges Γ (flatAtFirst a c u) (endAt a u) := by
  let w := Expr.one .flat a
  have m := endAtTyped (ha.wkLock w) (Judges.here (a:=w))
  have z : Judges ((Γ.snoc flat a).lock flat) (.var 0) (a.wk 0) := Judges.top (bottom _)
  have q := flatEndTyped (ha.wkLock a flat) (lockProp hc a flat) z
  have d := Judges.letFlat (LICS.Mode.refl plain) ha m (t:=flatEnd (a.wk 0) (c.wk 0) (.var 0))
    (by rw [branch, sub_endAt, ← branch, branch_wk]; exact q) hu
  rw [← sub_replace, sub_endAt, sub_replace, Expr.sub_wk] at d
  exact d

theorem flatProp : Judges Γ (flatProof a c) (prop (.one .flat a)) := by
  let w := Expr.one .flat a
  exact .lam (.flat ha) (flatAtFirstTyped (ha.wkLock w) (lockProp hc w) .here)

end
end RSTT.FlatParameters.Test
