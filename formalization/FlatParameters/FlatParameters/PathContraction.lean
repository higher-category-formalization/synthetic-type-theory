import FlatParameters.TestClosure

/-! LICS §2.1 defines isProp by contractible path spaces. A chosen
path between each pair gives those contractions by path induction,
without imposing a reflexivity computation rule on the chosen paths. -/
namespace RSTT.FlatParameters.HProp
open TT
variable {Γ : Env} {a x y c p : Expr} {i : Nat}

def isProp (a : Expr) := Expr.bind .pi a
  (.bind .pi (a.wk 0) (contraction (.two .ident (.var 1) (.var 0))))

def center (i : Nat) (a c x y : Expr) :=
  concat i a x x y (reverse i a x x (evaluate c x x)) (evaluate c x y)

def motiveBody (i : Nat) (a c x : Expr) :=
  Expr.two .ident (center i (shift2 a) (shift2 c) (shift2 x) (.var 1)) (.var 0)

def contractPath (i : Nat) (a c x y p : Expr) :=
  pathRec i a x (motiveBody i a c x) (redoLaw i a x x (evaluate c x x)) y p

def pathSpace (i : Nat) (a c x y : Expr) :=
  let d := Expr.two .ident x y
  Expr.pack (contraction d) (center i a c x y)
    (.bind .lam d (contractPath i (a.wk 0) (c.wk 0) (x.wk 0) (y.wk 0) (.var 0)))

def strengthen (i : Nat) (a c : Expr) :=
  Expr.bind .lam a (.bind .lam (a.wk 0)
    (pathSpace i (shift2 a) (shift2 c) (.var 1) (.var 0)))

def weaken (a c : Expr) :=
  Expr.bind .lam a (.bind .lam (a.wk 0)
    (.one .fst (evaluate (shift2 c) (.var 1) (.var 0))))

theorem sub_isProp (s : Sub) (a : Expr) :
    sub s (isProp a) = isProp (sub s a) := by
  simp only [isProp, sub, sub_wk, sub_contraction]; rfl

theorem wk_isProp (a : Expr) : (isProp a).wk 0 = isProp (a.wk 0) := by
  simp only [wk_subst,sub_isProp]

theorem sub_center (s : Sub) (i : Nat) (a c x y : Expr) :
    sub s (center i a c x y) = center i (sub s a) (sub s c) (sub s x) (sub s y) := by
  simp only [center,concat_sub,reverse_sub,evaluate,sub]

theorem wk_center (i : Nat) (a c x y : Expr) :
    (center i a c x y).wk 0 = center i (a.wk 0) (c.wk 0) (x.wk 0) (y.wk 0) := by
  simp only [wk_subst,sub_center]

theorem feedBody (i : Nat) (a c x y p : Expr) :
    sub (feed y p) (motiveBody i a c x) = .two .ident (center i a c x y) p := by
  simp only [motiveBody,sub,sub_center,feed0,feed1,feed2]

theorem sub_contractPath (s : Sub) (i : Nat) (a c x y p : Expr) :
    sub s (contractPath i a c x y p) =
      contractPath i (sub s a) (sub s c) (sub s x) (sub s y) (sub s p) := by
  simp only [contractPath, motiveBody, sub_center, pathRec, pathMotive, identAt, evaluate,
    redoLaw, redoType, redo, concat_sub, reverse_sub, sub, shift2, sub_wk]; rfl

theorem sub_pathSpace (s : Sub) (i : Nat) (a c x y : Expr) :
    sub s (pathSpace i a c x y) = pathSpace i (sub s a) (sub s c) (sub s x) (sub s y) := by
  simp only [pathSpace, sub_center, sub_contractPath, sub_contraction, sub, sub_wk]; rfl

theorem sub_strengthen (s : Sub) (i : Nat) (a c : Expr) :
    sub s (strengthen i a c) = strengthen i (sub s a) (sub s c) := by
  simp only [strengthen, sub_pathSpace, shift2, sub, sub_wk]; rfl

theorem sub_weaken (s : Sub) (a c : Expr) :
    sub s (weaken a c) = weaken (sub s a) (sub s c) := by
  simp only [weaken, evaluate, shift2, sub, sub_wk]; rfl

theorem isPropTyped (ha : Judges Γ a (.univ i)) : Judges Γ (isProp a) (.univ i) := by
  have k := Judges.pi ha (Judges.pi (ha.wk a) (contractionTyped
    (.ident ((ha.wk a).wk (a.wk 0)) ((Judges.here (Γ:=Γ) (a:=a)).wk (a.wk 0)) .here)))
  simp only [Nat.max_self] at k
  exact k

theorem atPoints (hc : Judges Γ c (isProp a)) (hx : Judges Γ x a) (hy : Judges Γ y a) :
    Judges Γ (evaluate c x y) (contraction (.two .ident x y)) := by
  have m := hc.app hx
  rw [← sub_replace, sub, sub_contraction, sub_replace, Expr.sub_wk] at m
  change Judges Γ _ (.bind .pi a (contraction (.two .ident (x.wk 0) (.var 0)))) at m
  have t := m.app hy
  rw [← sub_replace, sub_contraction, sub_replace, Expr.subst, Expr.sub_wk] at t
  exact t

theorem weakenTyped (ha : Judges Γ a (.univ i)) (hc : Judges Γ c (isProp a)) :
    Judges Γ (weaken a c) (Test.prop a) := by
  let z := a.wk 0
  have k := (hc.wk a).wk z
  rw [wk_isProp, wk_isProp] at k
  exact .lam ha (.lam (ha.wk a) (.fst
    (atPoints k ((Judges.here (a:=a)).wk z) (Judges.here (a:=z)))))

section
variable (ha : Judges Γ a (.univ i)) (hc : Judges Γ c (Test.prop a))
include ha hc

theorem centerTyped (hx : Judges Γ x a) (hy : Judges Γ y a) :
    Judges Γ (center i a c x y) (.two .ident x y) :=
  ha.concat hx hx hy (ha.reverse hx hx (Test.applyProp hc hx hx)) (Test.applyProp hc hx hy)

theorem contractPathTyped (hx : Judges Γ x a) (hy : Judges Γ y a)
    (hp : Judges Γ p (.two .ident x y)) :
    Judges Γ (contractPath i a c x y p) (.two .ident (center i a c x y) p) := by
  have k := centerTyped (alongLift ha a x) (Test.wkProp (Test.wkProp hc a) (identAt x))
    (alongLift hx a x) (alongPoint Γ a x)
  have m := Judges.ident
    (.ident (alongLift ha a x) (alongLift hx a x) (alongPoint Γ a x)) k (alongPath Γ a x)
  have d := redoLawTyped ha hx hx (Test.applyProp hc hx hx)
  rw [← feedBody]
  exact pathRecTyped ha hx m (by rw [feedBody]; exact d) hy hp

theorem pathSpaceTyped (hx : Judges Γ x a) (hy : Judges Γ y a) :
    Judges Γ (pathSpace i a c x y) (contraction (.two .ident x y)) := by
  let d := Expr.two .ident x y
  have t := Judges.ident ha hx hy
  have k := contractPathTyped (ha.wk d) (Test.wkProp hc d) (hx.wk d) (hy.wk d)
    (Judges.here (a:=d))
  rw [← wk_center] at k
  refine Judges.pack (contractionTyped t) (centerTyped ha hc hx hy) ?_
  rw [Expr.subst, Expr.sub_wk]
  exact .lam t k

theorem strengthenTyped : Judges Γ (strengthen i a c) (isProp a) := by
  let z := a.wk 0
  exact .lam ha (.lam (ha.wk a) (pathSpaceTyped ((ha.wk a).wk z)
    (Test.wkProp (Test.wkProp hc a) z) ((Judges.here (a:=a)).wk z) (Judges.here (a:=z))))

end
end RSTT.FlatParameters.HProp
