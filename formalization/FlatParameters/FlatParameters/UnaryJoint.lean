import FlatParameters.UnaryCoordinates
import FlatParameters.TestIteration

/-! Joint coverage by two arrows survives all finite interval
powers on flat data. Transpose the dependent predicate, prove it
using the original cover, and transpose back. -/

namespace RSTT.FlatParameters.Probes
open TT Transpose LICS.Mode Detection.Assembly
set_option maxRecDepth 22000
set_option maxHeartbeats 2800000
variable {Γ : Env} {x y a b f g p c h q z : Expr}

/-- Both the test predicate and the two input sections are flat.
The sections themselves take ordinary arguments. -/
def Joint (Γ : Env) (x y a f g : Expr) :=
  ∀ {p c l r : Expr},
    Judges (Γ.lock flat) p (a.fn (.univ 0)) →
    Judges (Γ.lock flat) c (Test.pointwise a p) →
    Judges (Γ.lock flat) l (Display.sections x p f) →
    Judges (Γ.lock flat) r (Display.sections y p g) →
    ∃ u, Judges (Γ.lock flat) u (Ext.pi a p)

theorem identBeta (a q : Expr) : Conv (.two .app (Canonical.idFn a) q) q := by
  apply Conv.trans .beta
  exact .refl _

def unitAt (n : Nat) (x : Expr) := act n x (Canonical.idFn x)
theorem unitTyped (n : Nat) (hx : Judges Γ x (.univ 0)) :
    Judges Γ (unitAt n x) ((cubes n x).fn (cubes n x)) := actTyped n hx (Canonical.idTyped hx)

theorem wk_unit (n : Nat) (x : Expr) : (unitAt n x).wk 0 = unitAt n (x.wk 0) :=
  wk_act n x (Canonical.idFn x)

def unitPath : Nat → Expr → Expr → Expr
| 0, _, q => .one .refl q
| n+1, x, q =>
  let r := Expr.two .app (unitAt (n+1) x) q
  Ext.apply 0 Detection.I (.bind .lam Detection.I ((cubes n x).wk 0))
    r q (.bind .lam Detection.I (unitPath n (x.wk 0) (Display.eval q)))

theorem unitPathTyped (n : Nat) (hx : Judges Γ x (.univ 0)) (hq : Judges Γ q (cubes n x)) :
    Judges Γ (unitPath n x q) (.two .ident (.two .app (unitAt n x) q) q) := by
  induction n generalizing Γ x q with
  | zero =>
    exact (Judges.refl hq).conv (.ident hx ((unitTyped 0 hx).applyFn hq) hq)
      (.two (identBeta x q).symm (.refl _))
  | succ n ih =>
    have h := (unitTyped (n+1) hx).applyFn hq
    have k := ih (hx.wk Detection.I) (next n hq)
    have hb := cubesTyped n hx
    rw [cubes_succ] at hq h
    refine Ext.bodyTyped (.basic .interval) (hb.wk Detection.I) h hq
      (.lam (.basic .interval) (k.conv (.ident (hb.wk Detection.I)
        ((h.wkFn Detection.I).applyFn .here) ((hq.wkFn Detection.I).applyFn .here)) ?_))
    apply Conv.two _ (.refl _)
    apply Conv.symm
    rw [← wk_unit,unitAt,act_succ]
    exact (Conv.two (convWk (powBeta _ _ _)) (.refl _)).trans
      (by rw [wk_after]; exact afterBeta _ _ _ _)

def unmate (n : Nat) (x a p f z : Expr) :=
  Expr.one .out (inverseTerm (.one .snd (comparisonAt 0 n x a p f)) (.one .introFlat z))

theorem unmateTyped (n : Nat) (hx : Judges (Γ.lock flat) x (.univ 0))
    (ha : Judges (Γ.lock flat) a (.univ 0)) (hf : Judges (Γ.lock flat) f (x.fn a))
    (hp : Judges (Γ.lock flat) p ((cubes n a).fn (.univ 0)))
    (hz : Judges (Γ.lock flat) z (tested n x p f)) :
    Judges (Γ.lock flat) (unmate n x a p f z) (Display.sections x (iterated n a p) f) :=
  .out (inverseAt (equivProof (cubeSections n hx.again ha.again hp.again hf.again))
    (.introFlat hz.again))

def toCube (n : Nat) (a p z : Expr) :=
  Expr.one .out (.two .app (.one .fst (comparisonAt 0 n a a p (Canonical.idFn a)))
    (.one .introFlat z))

theorem toCubeTyped (n : Nat) (ha : Judges (Γ.lock flat) a (.univ 0))
    (hp : Judges (Γ.lock flat) p ((cubes n a).fn (.univ 0)))
    (hz : Judges (Γ.lock flat) z (Ext.pi a (iterated n a p))) :
    Judges (Γ.lock flat) (toCube n a p z) (tested n a p (Canonical.idFn a)) := by
  have v := iteratedTyped n ha.again hp.again
  have u := hz.conv (Display.sectionsTyped ha v (Canonical.idTyped ha))
    (.bind (.refl _) (.two (.refl _) (identBeta (a.wk 0) (.var 0)).symm))
  exact .out ((Judges.fst (cubeSections n ha.again ha.again hp.again
    (Canonical.idTyped ha.again))).applyFn (.introFlat u.again))

def straighten (n : Nat) (a p z : Expr) :=
  let d := cubes n a
  Expr.bind .lam d
    (transport 0 (d.wk 0) (Display.eval (unitAt n a)) (Display.eval (p.wk 0))
      (Display.eval z) (.var 0) (unitPath n (a.wk 0) (.var 0)))

theorem straightenTyped (n : Nat) (ha : Judges Γ a (.univ 0))
    (hp : Judges Γ p ((cubes n a).fn (.univ 0)))
    (hz : Judges Γ z (tested n a p (Canonical.idFn a))) :
    Judges Γ (straighten n a p z) (Ext.pi (cubes n a) p) := by
  let d := cubes n a
  have hd := cubesTyped n ha
  have v := Judges.here (Γ:=Γ) (a:=cubes n a)
  have e := unitPathTyped n (ha.wk d) (by rw [← wk_cubes]; exact v)
  rw [← wk_unit] at e
  have w := Display.sectionAt (Display.sectionWk hz d) v
  have h := ((unitTyped n ha).wkFn d).applyFn v
  have k := Judges.transport (hd.wk d) h (Display.evalTyped (hp.wkFn d))
    (d:=Display.eval z) (by rw [Display.evalBeta]; exact w) v e
  rw [Display.evalBeta] at k
  exact .lam hd k

theorem jointCubes (n : Nat)
    (hx : Judges (Γ.lock flat) x (.univ 0)) (hy : Judges (Γ.lock flat) y (.univ 0))
    (ha : Judges (Γ.lock flat) a (.univ 0))
    (hf : Judges (Γ.lock flat) f (x.fn a)) (hg : Judges (Γ.lock flat) g (y.fn a))
    (h : Joint Γ x y a f g) :
    Joint Γ (cubes n x) (cubes n y) (cubes n a) (act n x f) (act n y g) := by
  intro p c l r hp hc hl hr
  obtain ⟨w,hw⟩ := h (iteratedTyped n ha.again hp.again)
    (Test.iteratedProp n ha.again hp.again hc.again)
    (unmateTyped n hx ha hf hp hl) (unmateTyped n hy ha hg hp hr)
  exact ⟨_, straightenTyped n ha hp (toCubeTyped n ha hp hw)⟩

end RSTT.FlatParameters.Probes
