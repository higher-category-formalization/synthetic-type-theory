import FlatParameters.UnaryConclusion

/-! Discharge the zero-dimensional comparison-display test. The
two inequalities form a product of propositions. At a flat datum
there is a point in this product, so every type is local for it. -/

namespace RSTT.FlatParameters.Probes.Comparison
open TT TT.Form TT.Induction Derivation Derivation.Disjunction Derivation.Horn
  Derivation.GluingHorn
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

def populated := all (U 0) fun p => all (U 0) fun q =>
  arr (mere p) (arr (mere q) (arr (Form.prod p q) (all (U 0) fun d =>
    TT.localAt (Form.prod p q) d)))

def moving := all (U 0) fun p => all (U 0) fun q =>
  arr (mere p) (arr (mere q) (all (Form.prod p q) fun w => all (Form.prod p q) fun x =>
    eq (pair (Form.prod p q) (fst w) (snd w)) x))

def go := lam etaType fun eta =>
  lam (U 0) fun p => lam (U 0) fun q => lam (mere p) fun u =>
  lam (mere q) fun v => lam (Form.prod p q) fun w =>
    let t := Form.prod p q
    let mk := pair t
    let root := mk (fst w) (snd w)
    lam t fun x =>
      let b := mk (fst x) (snd w)
      let z := mk (fst x) (snd x)
      let l := ap (lam p fun a => mk a (snd w)) (two u (fst w) (fst x))
      let h := ap (lam q (mk (fst x))) (two v (snd w) (snd x))
      let e := three eta p (const p q) x
      chain 0 t root z x (chain 0 t root b z l h) e

def fromPoint := lam quasi fun inv => lam fe fun ext => lam moving fun go =>
  lam (U 0) fun p => lam (U 0) fun q => lam (mere p) fun u =>
  lam (mere q) fun v => lam (Form.prod p q) fun w => lam (U 0) fun d =>
    let t := Form.prod p q
    let mk := pair t
    let c := lam d (const t)
    let root := mk (fst w) (snd w)
    let r := lam (arr t d) fun f => app f root
    let move := five go p q u v w
    let right := lam (arr t d) fun f =>
      five ext t (const t d) (app c (app r f)) f (lam t fun x => ap f (app move x))
    six inv d (arr t d) c r (lam d refl) right

def populatedArgs := arr quasi (arr fe (arr moving populated))
def originRule := all (U 0) fun a => all a fun e => all (op a) fun m =>
  arr (GluingHorn.set a) (all (Unary.site a m) fun z =>
    arr (required a e m (fst z)) (app (Unary.valid a e m) z))
def origin := lam populated fun get =>
  lam (U 0) fun a => lam a fun e => lam (op a) fun m =>
  lam (GluingHorn.set a) fun set => lam (Unary.site a m) fun z =>
  lam (required a e m (fst z)) fun law =>
    let f := fst z
    let i := fst (snd z)
    let d := fst (snd (snd z))
    let y := app f e
    let x := app f i
    let b := two m y i
    six get (ord m b x) (ord m x y) (two set (two m b x) b)
      (two set (two m x y) x) (app law i) d

theorem goChecked : Every .empty (go 0) (arr etaType moving 0) :=
  validate (by unfold accepts; decide +kernel)
theorem fromPointChecked : Every .empty (fromPoint 0) (populatedArgs 0) :=
  validate (by unfold accepts; decide +kernel)
theorem originChecked : Every .empty (origin 0) (arr populated originRule 0) :=
  validate (by unfold accepts; decide +kernel)

def pop := Expr.two .app (evaluate (fromPoint 0) (qinvRule 0).read extProof.read)
  (.two .app (go 0) etaTerm.read)
def initial := evaluate (evaluate (.two .app (origin 0) pop) (I 0) (hi 0)) (meet 0)
  (.basic .intervalSet)
def initialRule := all (Unary.site I meet) fun z =>
  arr (required I hi meet (fst z)) (app (Unary.valid I hi meet) z)

theorem initialTyped (Γ : Env) : Judges Γ initial (initialRule 0) := by
  have v : Judges Γ (fromPoint 0) (populatedArgs 0) := fromPointChecked.closed 0 Γ
  have w : Judges Γ (.two .app (go 0) etaTerm.read) (moving 0) :=
    (goChecked.app etaTyped).closed 0 Γ
  have t : Judges Γ (origin 0) (arr populated originRule 0) := originChecked.closed 0 Γ
  have u := t.app (((v.app (qinv Γ 0)).app (feTyped.closed 0 Γ)).app w)
  exact (((u.app (.basic .interval)).app (.basic .hi)).app (.basic .meet)).app (.basic .intervalSet)

variable {Γ : Env} {p : Expr}

theorem atOrigin (r : Units (Unary.fresh Γ 0)) (e : Tests r Triangle.shape) :
    ∃ z, Judges (Unary.context Γ 0) z (Unary.testPoint 0) := by
  have w : Judges ((Unary.fresh Γ 0).lock .flat) (.var 0) Unary.base :=
    Judges.top (LICS.Mode.bottom _)
  obtain ⟨z,hz⟩ := flatBounds r e (.fst w)
  exact ⟨_, ((initialTyped _).app w.fromLock).app hz.fromLock⟩

def positive (Γ : Env) :=
  ∀ n, ∃ z, Judges (Unary.context Γ (n+1)) z (Unary.testPoint (n+1))

theorem remaining (r : Units (Unary.fresh Γ 0)) (e : Tests r Triangle.shape) :
    Unary.onCubes Γ ↔ positive Γ := by
  refine ⟨fun h n => h (n+1), fun h n => ?_⟩
  cases n with
  | zero => exact atOrigin r e
  | succ n => exact h n

theorem gluingFromPositive
    (sep : Detection.SeparatesAt 1 (fun Δ a => ∃ t, Judges Δ t a))
    (r : Units (Unary.fresh Γ 0)) (e : Tests r Triangle.shape)
    (h : positive Γ) (hp : Judges Γ p TT.cat) :
    ∃ t, Judges Γ t
      (Categories.inner (Directed.product (.one .fst p)) (Directed.familyOn (.one .fst p))) :=
  Unary.gluing sep (Unary.fromCubes ((remaining r e).2 h)) hp

end RSTT.FlatParameters.Probes.Comparison
