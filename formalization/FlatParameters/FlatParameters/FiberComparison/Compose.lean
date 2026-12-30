import FlatParameters.FiberComparison.Equivalences

/-! Composition and identity equivalences in arbitrary contexts. -/
namespace RSTT.FlatParameters.Equiv
open TT
variable {Γ : Env} {a b c f g u v x y p q e h : Expr} {i j k : Nat}

def combine (i : Nat) (a f g u v x p q : Expr) :=
  let y := Expr.two .app f x
  concat i a (.two .app u (twice v g y)) (.two .app u y) x (.two .ap u p) q

theorem combineTyped (ha : Judges Γ a (.univ i)) (hc : Judges Γ c (.univ k))
    (hf : Judges Γ f (a.fn b)) (hg : Judges Γ g (b.fn c))
    (hu : Judges Γ u (b.fn a)) (hv : Judges Γ v (c.fn b)) (hx : Judges Γ x a)
    (hp : Judges Γ p (roundTrip v g (.two .app f x))) (hq : Judges Γ q (roundTrip u f x)) :
    Judges Γ (combine i a f g u v x p q)
      (roundTrip (after c u v) (after a g f) x) := by
  have z := hf.applyFn hx
  have w := hv.applyFn (hg.applyFn z)
  have d := ha.concat (hu.applyFn w) (hu.applyFn z) hx (hu.ap w z hp) hq
  have m : Conv (twice (after c u v) (after a g f) x) (.two .app u (twice v g (.two .app f x))) :=
    .trans (.two (.refl _) (afterBeta _ _ _ _)) (afterBeta _ _ _ _)
  exact d.conv (roundTripTyped ha (hc.after hu hv) (ha.after hg hf) hx) (.two m.symm (.refl _))

def fwd (e : Expr) := Expr.one .fst e
def inv (b e : Expr) := backwards b (.one .snd e)

def forward (a e h : Expr) := after a (fwd h) (fwd e)
def backward (b c e h : Expr) := after c (inv b e) (inv c h)

def leftAt (i : Nat) (a b c e h x : Expr) :=
  combine i a (fwd e) (fwd h) (inv b e) (inv c h) x
    (leftPath b (fwd h) (.one .snd h) (.two .app (fwd e) x))
    (leftPath a (fwd e) (.one .snd e) x)

def rightAt (k : Nat) (b c e h y : Expr) :=
  combine k c (inv c h) (inv b e) (fwd h) (fwd e) y
    (counitPath (.one .snd e) (.two .app (inv c h) y)) (counitPath (.one .snd h) y)

def left (i : Nat) (a b c e h : Expr) :=
  Expr.bind .lam a (leftAt i (a.wk 0) (b.wk 0) (c.wk 0) (e.wk 0) (h.wk 0) (.var 0))

def right (k : Nat) (b c e h : Expr) :=
  Expr.bind .lam c (rightAt k (b.wk 0) (c.wk 0) (e.wk 0) (h.wk 0) (.var 0))

def compose (i k : Nat) (a b c e h : Expr) :=
  Expr.pack (equivType a c) (forward a e h)
    (QuasiInverse.isEquiv i k a c (forward a e h) (backward b c e h)
      (left i a b c e h) (right k b c e h))

theorem wk_forward (a e h : Expr) :
    (forward a e h).wk 0 = forward (a.wk 0) (e.wk 0) (h.wk 0) := wk_after _ _ _

theorem wk_backward (b c e h : Expr) :
    (backward b c e h).wk 0 = backward (b.wk 0) (c.wk 0) (e.wk 0) (h.wk 0) := by
  unfold backward inv
  rw [wk_after, wk_backwards, wk_backwards]; rfl

section
variable (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j)) (hc : Judges Γ c (.univ k))
    (he : Judges Γ e (equivType a b)) (hh : Judges Γ h (equivType b c))
include ha hb hc he hh

theorem leftAtTyped (hx : Judges Γ x a) :
    Judges Γ (leftAt i a b c e h x) (roundTrip (backward b c e h) (forward a e h) x) :=
  combineTyped ha hc (.fst he) (.fst hh) (inverseMap hb (equivProof he))
    (inverseMap hc (equivProof hh)) hx
    (inverseLeft hb hc (.fst hh) (equivProof hh) ((Judges.fst he).applyFn hx))
    (inverseLeft ha hb (.fst he) (equivProof he) hx)

theorem rightAtTyped (hy : Judges Γ y c) :
    Judges Γ (rightAt k b c e h y) (roundTrip (forward a e h) (backward b c e h) y) :=
  combineTyped hc ha (inverseMap hc (equivProof hh)) (inverseMap hb (equivProof he))
    (.fst hh) (.fst he) hy
    (inverseRight hb (.fst he) (equivProof he) ((inverseMap hc (equivProof hh)).applyFn hy))
    (inverseRight hc (.fst hh) (equivProof hh) hy)

theorem leftTyped :
    Judges Γ (left i a b c e h) (homotopyId a (backward b c e h) (forward a e h)) := by
  rw [homotopyId, wk_backward, wk_forward]
  exact .lam ha (leftAtTyped (ha.wk a) (hb.wk a) (hc.wk a) (wkEquiv he a) (wkEquiv hh a) .here)

theorem rightTyped :
    Judges Γ (right k b c e h) (homotopyId c (forward a e h) (backward b c e h)) := by
  rw [homotopyId, wk_backward, wk_forward]
  exact .lam hc (rightAtTyped (ha.wk c) (hb.wk c) (hc.wk c) (wkEquiv he c) (wkEquiv hh c) .here)

theorem composeTyped : Judges Γ (compose i k a b c e h) (equivType a c) := by
  have u := ha.after (Judges.fst hh) (.fst he)
  have v := hc.after (inverseMap hb (equivProof he)) (inverseMap hc (equivProof hh))
  exact packEquiv ha hc u (QuasiInverse.isEquivTyped ha hc u v
    (leftTyped ha hb hc he hh) (rightTyped ha hb hc he hh))

end

def identity (i : Nat) (a : Expr) :=
  let f := Expr.bind .lam a (.var 0)
  let p := Expr.bind .lam a (.one .refl (.var 0))
  Expr.pack (equivType a a) f (QuasiInverse.isEquiv i i a a f f p p)

theorem identityTyped (ha : Judges Γ a (.univ i)) :
    Judges Γ (identity i a) (equivType a a) := by
  let f := Expr.bind .lam a (.var 0)
  have h : Judges Γ f (a.fn a) := .lam ha .here
  have v := h.wkFn a
  have t := Judges.here (a:=a) (Γ:=Γ)
  have u := roundTripTyped (ha.wk a) v v t
  have k : Conv (twice (f.wk 0) (f.wk 0) (.var 0)) (.var 0) :=
    .trans .beta .beta
  have p := Judges.lam ha ((Judges.refl t).conv u (.two k.symm (.refl _)))
  exact packEquiv ha ha h (QuasiInverse.isEquivTyped ha ha h h p p)

end RSTT.FlatParameters.Equiv
