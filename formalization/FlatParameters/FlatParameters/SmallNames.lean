import FlatParameters.NamesThick

/-! A flat witness to the four tests gives a flat name, for a base
in U₀ or U₁. No raising rule on universes is used. -/
namespace RSTT.FlatParameters.Derivation.SmallNames
open TT Products Transpose LICS.Mode
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000
variable {Γ : Env} {n m : Nat} {x y f a p : Expr}

open Categories (names four)

theorem sub_thick (s : Sub) (x : Expr) : sub s (thick x) = thick (sub s x) := by
  simp only [thick,sub_pairOf,point,identAt,sub,sub_wk]; rfl

theorem sub_up (s : Sub) (x a : Expr) : sub s (up x a) = up (sub s x) (sub s a) := by
  simp only [up,project,sub_after,sub,sub_thick]; rfl

theorem wk_up (x a : Expr) : (up x a).wk 0 = up (x.wk 0) (a.wk 0) := by
  simp only [wk_subst,sub_up]

theorem wk_thick (x : Expr) : (thick x).wk 0 = thick (x.wk 0) := by
  simp only [wk_subst,sub_thick]

def recover (x a r : Expr) := FamilyPaths.along x (down x a) a
  (cut (thick x) x (insert x) (up x a) r) (.one .eta a)
def back (x a : Expr) :=
  Expr.bind .lam (names (thick x) (up x a)) (recover (x.wk 0) (a.wk 0) (.var 0))

theorem recoverTyped {r : Expr} (hx : Judges Γ x (.univ 0))
    (ha : Judges Γ a (x.fn (.univ 0))) (hr : Judges Γ r (names (thick x) (up x a))) :
    Judges Γ (recover x a r) (names x a) :=
  FamilyPaths.alongTyped (Nat.zero_le 1) hx (downTyped hx ha) ha
    (cutTyped (thickTyped hx) hx (insertTyped hx) (upTyped hx ha) hr) (retract hx ha)

theorem backTyped (hx : Judges Γ x (.univ 0)) (ha : Judges Γ a (x.fn (.univ 0))) :
    Judges Γ (back x a) ((names (thick x) (up x a)).fn (names x a)) := by
  have u := Judges.here (Γ:=Γ) (a:=names (thick x) (up x a))
  rw [wk_names,wk_thick,wk_up] at u
  rw [Expr.fn,wk_names]
  exact .lam (Categories.namesTyped (thickTyped hx) (upTyped hx ha))
    (recoverTyped (hx.wk _) (ha.wkFn _) u)

def large (x a p : Expr) := inverseTerm (.one .snd (Categories.classify x a)) p

theorem largeTyped (hx : Judges (Γ.lock flat) x (.univ 1))
    (ha : Judges (Γ.lock flat) a (x.fn (.univ 0)))
    (hp : Judges Γ p (.one .flat (four x a))) :
    Judges Γ (large x a p) (.one .flat (names x a)) :=
  inverseAt (equivProof (Categories.classifyTyped hx ha)) hp

def small (x a p : Expr) :=
  let h := Expr.two .app (.one .mapFlat (pull x (thick x) (project x) a)) p
  Expr.two .app (.one .mapFlat (back x a)) (large (thick x) (up x a) h)

theorem smallTyped (hx : Judges (Γ.lock flat) x (.univ 0))
    (ha : Judges (Γ.lock flat) a (x.fn (.univ 0)))
    (hp : Judges Γ p (.one .flat (four x a))) :
    Judges Γ (small x a p) (.one .flat (names x a)) := by
  have h := (Judges.mapFlat (pullTyped hx (thickTyped hx) (projectTyped hx) ha)).applyFn hp
  have k := largeTyped (thickTyped hx) (upTyped hx ha) h
  exact (Judges.mapFlat (backTyped hx ha)).applyFn k

def classify (n : Nat) (x a p : Expr) := if n = 0 then small x a p else large x a p

theorem classifyTyped (hn : n = 0 ∨ n = 1) (hx : Judges (Γ.lock flat) x (.univ n))
    (ha : Judges (Γ.lock flat) a (x.fn (.univ 0)))
    (hp : Judges Γ p (.one .flat (four x a))) :
    Judges Γ (classify n x a p) (.one .flat (names x a)) := by
  rcases hn with rfl|rfl
  · exact smallTyped hx ha hp
  · exact largeTyped hx ha hp

end RSTT.FlatParameters.Derivation.SmallNames
