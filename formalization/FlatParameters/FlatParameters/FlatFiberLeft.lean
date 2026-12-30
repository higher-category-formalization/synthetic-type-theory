import FlatParameters.Repack

/-! The composite back ∘ forward is homotopic to the identity.
Use Axiom 3 on the path component, then Σ elimination on the pair. -/
namespace RSTT.FlatParameters
open TT LICS.Mode
variable {Γ : Env} {a b f g x y t z p : Expr} {i j : Nat}

def roundTrip (g f z : Expr) := Expr.two .ident (twice g f z) z

theorem roundTripTyped (ha : Judges Γ a (.univ i))
    (hg : Judges Γ g (b.fn a)) (hf : Judges Γ f (a.fn b)) (hz : Judges Γ z a) :
    Judges Γ (roundTrip g f z) (.univ i) :=
  .ident ha (hg.applyFn (hf.applyFn hz)) hz

theorem flatRoundTrip (ha : Judges (Γ.lock flat) a (.univ i))
    (hg : Judges Γ g (b.fn (.one .flat a))) (hf : Judges Γ f ((Expr.one .flat a).fn b))
    (hz : Judges Γ z (.one .flat a))
    (hp : Judges (Γ.snoc flat a) p (roundTrip (g.wk 0) (f.wk 0) (.one .introFlat (.var 0)))) :
    Judges Γ (.bind .letFlat z p) (roundTrip g f z) := by
  let d := Expr.one .flat a
  have m := roundTripTyped ((Judges.flat ha).wk d) (hg.wkFn d) (hf.wkFn d) .here
  have e : branch (roundTrip (g.wk 0) (f.wk 0) (.var 0)) =
      roundTrip (g.wk 0) (f.wk 0) (.one .introFlat (.var 0)) := by
    have w (x : Expr) : sub boxTop (x.wk 0) = x.wk 0 := branch_wk x
    simp only [branch, roundTrip, twice, sub, w]; rfl
  have h := Judges.letFlat (LICS.Mode.refl plain) ha m (e.symm ▸ hp) hz
  simp only [roundTrip, twice, Expr.subst, Expr.sub_wk] at h
  exact h

namespace FlatFiber

def fiberBody (f y : Expr) :=
  Expr.two .ident (.two .app (f.wk 0) (.var 0)) (y.wk 0)

def leftBoxPath (i j : Nat) (a b f y t : Expr) :=
  let x := Expr.one .fst t
  let p := Expr.one .introFlat (.one .snd t)
  let v := Expr.two .flatId (.two .app f x) y
  let q := Expr.two .ap (.one .mapFlat (pairMap a f y x)) (counitPath v p)
  let u := Expr.one .introFlat t
  let w := Expr.one .introFlat (repack (fiber a f y) t)
  let r := inverseTerm (.two .flatId (repack (fiber a f y) t) t)
    (.one .introFlat (repackPath a (fiberBody f y) t))
  concat (max i j) (left a f y) (twice (back j a b f y) (forward a f y) u) w u q r

def leftPathAt (i j : Nat) (a b f y z : Expr) :=
  Expr.bind .letFlat z
    (leftBoxPath i j (a.wk 0) (b.wk 0) (f.wk 0) (y.wk 0) (.var 0))

theorem wk_forward (a f y : Expr) :
    (forward a f y).wk 0 = forward (a.wk 0) (f.wk 0) (y.wk 0) := by
  rw [wk_subst, wk_subst, wk_subst, wk_subst, sub_forward]

theorem wk_back (j : Nat) (a b f y : Expr) :
    (back j a b f y).wk 0 = back j (a.wk 0) (b.wk 0) (f.wk 0) (y.wk 0) := by
  rw [wk_subst, wk_subst, wk_subst, wk_subst, wk_subst, sub_back]

theorem fiberBodyTyped (_ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j))
    (hf : Judges Γ f (a.fn b)) (hy : Judges Γ y b) :
    Judges (Γ.bind a) (fiberBody f y) (.univ j) :=
  .ident (hb.wk a) ((hf.wkFn a).applyFn .here) (hy.wk a)

section
variable (ha : Judges (Γ.lock flat) a (.univ i)) (hb : Judges (Γ.lock flat) b (.univ j))
    (hf : Judges (Γ.lock flat) f (a.fn b)) (hy : Judges (Γ.lock flat) y b)
include ha hb hf hy

theorem leftBoxPathTyped (ht : Judges (Γ.lock flat) t (fiber a f y)) :
    Judges Γ (leftBoxPath i j a b f y t)
      (roundTrip (back j a b f y) (forward a f y) (.one .introFlat t)) := by
  have hw := fiberTyped ha hb hf hy
  have hx := Judges.fst ht
  have hp := Judges.introFlat (pathOfFiber ht)
  have v := Judges.flatId hb (hf.applyFn hx) hy
  have m := pathMapTyped hb (hf.applyFn hx) hy
  have u := m.applyFn (inverseAt v hp)
  have l := (Judges.mapFlat (pairMapTyped ha hb hf hy hx)).ap u hp (rightLaw v hp)
  have w := repackTyped hw ht
  have r := boxPath hw w ht (repackPathTyped ha (fiberBodyTyped ha hb hf hy) ht)
  have t₀ := Judges.introFlat ht
  have t₁ := (backTyped ha hb hf hy).applyFn ((forwardTyped ha hb hf hy).applyFn t₀)
  have t₂ := Judges.introFlat w
  have k : Conv (twice (back j a b f y) (forward a f y) (.one .introFlat t))
      (.two .app (.one .mapFlat (pairMap a f y (.one .fst t)))
        (.two .app (pathMap j b (.two .app f (.one .fst t)) y)
          (inverseTerm (.two .flatId (.two .app f (.one .fst t)) y)
            (.one .introFlat (.one .snd t))))) :=
    Conv.trans (.two (.refl _) (forwardIntro _ _ _ _)) (backPack _ _ _ _ _ _ _)
  have q := l.conv (.ident (.flat hw) t₁ t₂)
    (.two k.symm (.trans .mapFlat (.one (pairMapBeta _ _ _ _ _))))
  exact Judges.concat (.flat hw) t₁ t₂ t₀ q r

theorem leftPathAtTyped (hz : Judges Γ z (left a f y)) :
    Judges Γ (leftPathAt i j a b f y z) (roundTrip (back j a b f y) (forward a f y) z) := by
  let w := fiber a f y
  have k : Judges ((Γ.snoc flat w).lock flat) (.var 0) (w.wk 0) := Judges.top (bottom _)
  unfold w at k
  rw [wk_fiber] at k
  refine flatRoundTrip (fiberTyped ha hb hf hy) (backTyped ha hb hf hy)
    (forwardTyped ha hb hf hy) hz ?_
  rw [wk_forward, wk_back]
  exact leftBoxPathTyped (ha.wkLock w flat) (hb.wkLock w flat)
    (hf.lockFn w flat) (hy.wkLock w flat) k

end
end FlatFiber
end RSTT.FlatParameters
