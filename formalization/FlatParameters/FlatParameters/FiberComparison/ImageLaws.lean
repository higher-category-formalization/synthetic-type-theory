import FlatParameters.FiberComparison.ImagePath

/-! One law by J in the original domain, the other by J in the
contractible fiber over the image of the endpoint. -/
namespace RSTT.FlatParameters.Image
open TT
variable {Γ : Env} {a b f x y z p q : Expr} {i j : Nat}

def route (i : Nat) (a f x : Expr) :=
  let v := canonical a f x
  Expr.bind .lam (.two .ident v v)
    (readPath i (a.wk 0) (f.wk 0) (x.wk 0) (.one .fst (v.wk 0)) (v.wk 0) (.var 0))

def base (i j : Nat) (a f p x : Expr) :=
  let y := Expr.two .app f x
  let u := canonical a f x
  Expr.two .ap (route i a f x) (redoLaw (max i j) (fiber a f y) (chosen p y) u
    (.two .app (.one .snd (.two .app p y)) u))

def firstType (i j : Nat) (a f p x y q : Expr) :=
  roundTrip (inversePath i j a f p x y) (imagePath j a f x y) q

def firstBody (i j : Nat) (a f p x : Expr) :=
  firstType i j (shift2 a) (shift2 f) (shift2 p) (shift2 x) (.var 1) (.var 0)

def first (i j : Nat) (a f p x y q : Expr) :=
  pathRec i a x (firstBody i j a f p x) (base i j a f p x) y q

def knownType (i j : Nat) (a f y z q : Expr) :=
  Expr.two .ident (actPath j a f (.one .fst z) y (readPath i a f y (.one .fst z) z q)) (.one .snd z)

def knownBody (i j : Nat) (a f y : Expr) :=
  knownType i j (shift2 a) (shift2 f) (shift2 y) (.var 1) (.var 0)

def known (i j : Nat) (a f y z q : Expr) :=
  pathRec j (fiber a f (.two .app f y)) (canonical a f y) (knownBody i j a f y)
    (.one .refl (.one .refl (.two .app f y))) z q

def second (i j : Nat) (a f p x y q : Expr) :=
  let v := Expr.two .app f y
  let z := Expr.pack (fiber a f v) x q
  known i j a f y z (connect (max i j) a f p v (canonical a f y) z)

theorem sub_canonical (s : Sub) (a f x : Expr) :
    sub s (canonical a f x) = canonical (sub s a) (sub s f) (sub s x) := by
  simp only [canonical, sub, sub_fiber]

theorem wk_canonical (a f x : Expr) :
    (canonical a f x).wk 0 = canonical (a.wk 0) (f.wk 0) (x.wk 0) := by
  simp only [wk_subst, sub_canonical]

theorem routeBeta (i : Nat) (a f x q : Expr) :
    Conv (.two .app (route i a f x) q)
      (readPath i a f x (.one .fst (canonical a f x)) (canonical a f x) q) := by
  apply Conv.trans .beta
  rw [← sub_replace, sub_readPath]
  simp only [sub_replace, Expr.subst, Expr.sub_wk]; exact .refl _

theorem feedFirst (i j : Nat) (a f p x y q : Expr) :
    sub (feed y q) (firstBody i j a f p x) = firstType i j a f p x y q := by
  simp only [firstBody, firstType, roundTrip, twice, sub, sub_inversePath, sub_imagePath, feed0, feed1, feed2]

theorem feedKnown (i j : Nat) (a f y z q : Expr) :
    sub (feed z q) (knownBody i j a f y) = knownType i j a f y z q := by
  simp only [knownBody, knownType, sub, sub_actPath, sub_readPath, feed0, feed1, feed2]

section
variable (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j)) (hf : Judges Γ f (a.fn b))
include ha hb hf

theorem routeTyped (hx : Judges Γ x a) :
    let v := canonical a f x
    Judges Γ (route i a f x) ((Expr.two .ident v v).fn (.two .ident x x)) := by
  let v := canonical a f x
  let d := Expr.two .ident v v
  have w := canonicalTyped ha hb hf hx
  have m := canonicalTyped (ha.wk d) (hb.wk d) (hf.wkFn d) (hx.wk d)
  have q := Judges.here (Γ:=Γ) (a:=d)
  unfold d v at q
  rw [Expr.wk, wk_canonical] at q
  have r := readTyped (ha.wk d) (hb.wk d) (hf.wkFn d) (hx.wk d) m q
  unfold route
  dsimp only
  rw [wk_canonical]
  exact .lam (.ident (fiberTyped ha hb hf (hf.applyFn hx)) w w)
    (r.conv (.ident (ha.wk d) (hx.wk d) (hx.wk d)) (.two .fst (.refl _)))

theorem firstTypeTyped (hp : Judges Γ p (invertible a b f))
    (hx : Judges Γ x a) (hy : Judges Γ y a) (hq : Judges Γ q (.two .ident x y)) :
    Judges Γ (firstType i j a f p x y q) (.univ i) :=
  roundTripTyped (.ident ha hx hy) (inverseTyped ha hb hf hp hx hy) (mapTyped ha hb hf hx hy) hq

theorem baseTyped (hp : Judges Γ p (invertible a b f)) (hx : Judges Γ x a) :
    Judges Γ (base i j a f p x) (firstType i j a f p x x (.one .refl x)) := by
  have u := hf.applyFn hx
  have h := fiberTyped ha hb hf u
  have w := canonicalTyped ha hb hf hx
  have k := (routeTyped ha hb hf hx).ap (connectTyped h hp u w w) (.refl w) (connectSelf h hp u w)
  refine k.conv (firstTypeTyped ha hb hf hp hx hx (.refl hx)) (.two ?_ ?_)
  · apply Conv.trans (routeBeta _ _ _ _ _)
    apply Conv.symm
    exact .trans (.two (.refl _) (.trans (beta _ _ _ _ _ _) (actPathRefl _ _ _ _)))
      (inverseBeta _ _ _ _ _ _ _ _)
  · exact .trans (routeBeta _ _ _ _ _) (readRefl _ _ _ _)

theorem firstTyped (hp : Judges Γ p (invertible a b f))
    (hx : Judges Γ x a) (hy : Judges Γ y a) (hq : Judges Γ q (.two .ident x y)) :
    Judges Γ (first i j a f p x y q) (firstType i j a f p x y q) := by
  have m := firstTypeTyped (alongLift ha a x) (alongLift hb a x) (alongFn hf a x)
    (wkInvertible (wkInvertible hp a) (identAt x))
    (alongLift hx a x) (alongPoint Γ a x) (alongPath Γ a x)
  rw [← feedFirst]
  refine pathRecTyped ha hx m ?_ hy hq
  rw [feedFirst]
  exact baseTyped ha hb hf hp hx

theorem knownTypeTyped (hy : Judges Γ y a) (hz : Judges Γ z (fiber a f (.two .app f y)))
    (hq : Judges Γ q (.two .ident (canonical a f y) z)) :
    Judges Γ (knownType i j a f y z q) (.univ j) :=
  .ident (.ident hb (hf.applyFn (.fst hz)) (hf.applyFn hy))
    (actPathTyped ha (.fst hz) hy (readTyped ha hb hf hy hz hq) hb hf) (pathOfFiber hz)

theorem knownTyped (hy : Judges Γ y a) (hz : Judges Γ z (fiber a f (.two .app f y)))
    (hq : Judges Γ q (.two .ident (canonical a f y) z)) :
    Judges Γ (known i j a f y z q) (knownType i j a f y z q) := by
  let d := fiber a f (.two .app f y)
  let v := canonical a f y
  have u := hf.applyFn hy
  have w := canonicalTyped ha hb hf hy
  have s := alongPoint Γ d v
  have t := alongPath Γ d v
  unfold shift2 d at s
  unfold shift2 v at t
  rw [wk_fiber, wk_fiber] at s
  rw [wk_canonical, wk_canonical] at t
  have m := knownTypeTyped (alongLift ha d v) (alongLift hb d v)
    (alongFn hf d v) (alongLift hy d v) s t
  rw [← feedKnown]
  refine pathRecTyped (fiberTyped ha hb hf u) w m ?_ hz hq
  rw [feedKnown]
  refine (Judges.refl (Judges.refl u)).conv (knownTypeTyped ha hb hf hy w (.refl w)) (.two ?_ Conv.snd.symm)
  exact .symm (.trans (convAct _ _ _ _ .fst (readRefl _ _ _ _)) (actPathRefl _ _ _ _))

theorem secondTyped (hp : Judges Γ p (invertible a b f)) (hx : Judges Γ x a) (hy : Judges Γ y a)
    (hq : Judges Γ q (.two .ident (.two .app f x) (.two .app f y))) :
    Judges Γ (second i j a f p x y q)
      (roundTrip (imagePath j a f x y) (inversePath i j a f p x y) q) := by
  have u := hf.applyFn hy
  have w := canonicalTyped ha hb hf hy
  have z := pairFiber ha hb hf u hx hq
  have h := connectTyped (fiberTyped ha hb hf u) hp u w z
  have v := knownTyped ha hb hf hy z h
  refine v.conv (roundTripTyped (.ident hb (hf.applyFn hx) u)
    (mapTyped ha hb hf hx hy) (inverseTyped ha hb hf hp hx hy) hq) (.two ?_ .snd)
  apply Conv.trans (convAct _ _ _ _ .fst (.refl _))
  exact .symm (.trans (.two (.refl _) (inverseBeta _ _ _ _ _ _ _ _)) (beta _ _ _ _ _ _))

end
end RSTT.FlatParameters.Image
