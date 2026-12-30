import FlatParameters.RhoLift

/-! Fix an edge of the total space by a path. Local labels move back along this path. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

def edgeParams (n : Nat) (bind : Script → (Script → Script) → Script)
    (c : Script → Script → Script → Script → Script → Script → Script → Script) :=
  params n bind fun a p q k => bind (U n) fun l => bind (arr (full a q) l) fun edge =>
  bind (arr l (U 0)) (c a p q k l edge)

def labeled (a p q k edge pred : Script) :=
  piT (full a q) fun z => arr (app pred (app edge z)) (contr (small p k z))
def tag (b edge f : Script) := lam b fun z => path (app edge z) f

def rho (a p q k edge f : Script) :=
  let d := tag (full a q) edge f
  let r := totalAct a p q k
  let s := full a p
  let t := full a q
  eqv (Vertical.along s t r d) (Vertical.full t d) (Vertical.project s t r d)

def edgeLaw (a p q k l edge pred : Script) :=
  piT l fun f => arr (app pred f) (rho a p q k edge f)
def edgeType (n : Nat) := edgeParams n piT fun a p q k l edge pred =>
  arr (labeled a p q k edge pred) (edgeLaw a p q k l edge pred)

def edgeStep (n : Nat) := lam (liftType n) fun lift => lam (Vertical.liftType n) fun intro =>
  edgeParams n lam fun a p q k l edge pred =>
  let r := totalAct a p q k
  let t := full a q
  lam (labeled a p q k edge pred) fun h => lam l fun f => lam (app pred f) fun v =>
    let d := tag t edge f
    lam (Vertical.full t d) fun z =>
      let w := fst z
      let b := app edge w
      let back := elim 0 l b (lam l fun y => lam (path b y) fun _ =>
        arr (app pred y) (app pred b)) (idF (app pred b)) f (snd z)
      let c := bin h w (app back v)
      app (Vertical.act intro (full a p) t r d z) (app (act lift a p q k w) c)
def edgeArgs (n : Nat) := arr (liftType n) (arr (Vertical.liftType n) (edgeType n))
theorem edgeChecked0 : Every .empty (edgeStep 0).read (edgeArgs 0).read :=
  verified (t := edgeStep 0) (a := edgeArgs 0) 95 (by unfold derivable; decide +kernel)
theorem edgeChecked1 : Every .empty (edgeStep 1).read (edgeArgs 1).read :=
  verified (t := edgeStep 1) (a := edgeArgs 1) 95 (by unfold derivable; decide +kernel)

def edgeProof (n : Nat) := evaluate (edgeStep n).read (totalFiber n).read (shift n Vertical.liftProof.read)
theorem edgeReady0 (Γ : Env) : Judges Γ (edgeProof 0) (edgeType 0).read := by
  have h : Judges Γ (Script.app (edgeStep 0) (totalFiber 0)).read
      (arr (Vertical.liftType 0) (edgeType 0)).read :=
    (edgeChecked0.app totalReady0).closed 0 Γ
  exact h.app (Vertical.liftTyped.closed 0 Γ)
theorem edgeReady1 (Γ : Env) : Judges Γ (edgeProof 1) (edgeType 1).read := by
  have h : Judges Γ (Script.app (edgeStep 1) (totalFiber 1)).read
      (arr (Vertical.liftType 1) (edgeType 1)).read :=
    (edgeChecked1.app totalReady1).closed 0 Γ
  exact h.app (Vertical.liftTyped.closed 1 Γ)

end RSTT.FlatParameters.Derivation.Promotion.Rho
