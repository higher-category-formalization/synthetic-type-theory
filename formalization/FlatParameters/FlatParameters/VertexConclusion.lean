import FlatParameters.VertexObservations

/-! The first positive dimension of the actual locality display
uses no postulated inequality on open data. -/
namespace RSTT.FlatParameters.Probes.Threshold
open TT TT.Form TT.Induction Derivation Derivation.Disjunction Derivation.Horn
  Derivation.GluingHorn Transpose LICS.Mode Comparison
set_option maxRecDepth 26000
set_option maxHeartbeats 4100000
variable {Γ : Env} {q i x t p : Expr}

theorem populatedTyped (Γ : Env) : Judges Γ pop (populated 0) := by
  have v : Judges Γ (fromPoint 0) (populatedArgs 0) := fromPointChecked.closed 0 Γ
  have w : Judges Γ (.two .app (go 0) etaTerm.read) (moving 0) :=
    (goChecked.app etaTyped).closed 0 Γ
  exact ((v.app (qinv Γ 0)).app (feTyped.closed 0 Γ)).app w

def witnessRule := all (U 0) fun a => all a fun e => all (op a) fun m =>
  arr (GluingHorn.set a) (all (Unary.site a m) fun z =>
    arr (Unary.constraints e m z) (app (Unary.valid a e m) z))
def witness := lam populated fun get =>
  lam (U 0) fun a => lam a fun e => lam (op a) fun m =>
  lam (GluingHorn.set a) fun set => lam (Unary.site a m) fun z =>
  lam (Unary.constraints e m z) fun evidence =>
    let f := fst z
    let i := fst (snd z)
    let d := fst (snd (snd z))
    let y := app f e
    let x := app f i
    let b := two m y i
    six get (ord m b x) (ord m x y) (two set (two m b x) b)
      (two set (two m x y) x) evidence d

theorem witnessChecked : Every .empty (witness 0) (arr populated witnessRule 0) :=
  validate (by unfold accepts; decide +kernel)

theorem inhabitedPoint (hx : Judges Γ x Unary.base) (ht : Judges Γ t (boundsAt x)) :
    ∃ u, Judges Γ u (.two .app Unary.law x) := by
  have w : Judges datum (.var 0) Unary.base := .here
  have v : Judges datum (witness 0) (arr populated witnessRule 0) := witnessChecked.closed 0 _
  have l : ∃ a, Judges datum a ((boundsAt (.var 0)).fn (.two .app Unary.law (.var 0))) :=
    ⟨_, (((((v.app (populatedTyped _)).app (.basic .interval)).app (.basic .hi)).app
      (.basic .meet)).app (.basic .intervalSet)).app w⟩
  obtain ⟨a,ha⟩ := l
  have s : SubOK datum Γ (add none x) :=
    extend (a:=Unary.base) (μ:=plain) (start Γ) (by rw [constSub _ (Unary.baseTyped .empty)]; exact hx)
  have k := ha.replace s
  rw [sub_fn,sub_boundsAt,sub,sub,constSub _ (Unary.lawTyped .empty)] at k
  exact ⟨_, k.applyFn ht⟩

theorem onLine (r : Units Γ) (e : Tests r Triangle.shape)
    (hq : Judges (Γ.lock flat) q (eye.fn Unary.base))
    (hi : Judges Γ i eye) : ∃ u, Judges Γ u (.two .app Unary.law (.two .app q i)) := by
  obtain ⟨t,ht⟩ := lineBounds r e hq hi
  exact inhabitedPoint (hq.fromLock.applyFn hi) ht

theorem atEdge (r : Units (Unary.context Γ 1)) (e : Tests r Triangle.shape) :
    ∃ z, Judges (Unary.context Γ 1) z (Unary.testPoint 1) := by
  have w : Judges ((Unary.fresh Γ 1).lock flat) (.var 0) (eye.fn Unary.base) :=
    Judges.top (LICS.Mode.bottom _)
  exact onLine r e (w.lockFn eye) (Judges.here (a:=eye))

def higher (Γ : Env) :=
  ∀ n, ∃ z, Judges (Unary.context Γ (n+2)) z (Unary.testPoint (n+2))

theorem remainingHigher (r : Units (Unary.context Γ 1)) (e : Tests r Triangle.shape) :
    positive Γ ↔ higher Γ := by
  refine ⟨fun h n => h (n+1), fun h n => ?_⟩
  cases n with
  | zero => exact atEdge r e
  | succ n => exact h n

theorem gluingFromHigher
    (sep : Detection.SeparatesAt 1 (fun Δ a => ∃ t, Judges Δ t a))
    (r : Units (Unary.fresh Γ 0)) (e : Tests r Triangle.shape)
    (s : Units (Unary.context Γ 1)) (d : Tests s Triangle.shape)
    (h : higher Γ) (hp : Judges Γ p TT.cat) :
    ∃ t, Judges Γ t
      (Categories.inner (Directed.product (.one .fst p)) (Directed.familyOn (.one .fst p))) :=
  gluingFromPositive sep r e ((remainingHigher s d).2 h) hp

end RSTT.FlatParameters.Probes.Threshold
