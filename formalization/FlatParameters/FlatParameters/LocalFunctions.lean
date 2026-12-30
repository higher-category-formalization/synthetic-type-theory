import FlatParameters.LocalClosure

/-! Locality of dependent function spaces for any test object, including
the possibly uninhabited disjunction in the simpliciality test. -/

namespace RSTT.FlatParameters.Derivation.LocalFamilies
open TT Script Sorting PointedRezk
set_option maxRecDepth 17000
set_option maxHeartbeats 2600000

def canonical (t a x : Script) :=
  pair (toY t a x) x (refl (app (con t a) x))

def returnAt (t a h x : Script) :=
  ap (lam (toY t a x) fst) (app (snd (app h (app (con t a) x))) (canonical t a x))

def piSpec (n : Nat) := piT (U n) fun t => piT (U n) fun a =>
  piT (arr a (U n)) fun p => arr (piT a fun x => localType t (app p x))
    (localType t (piT a (app p)))

def piBody := lam (qinvType 0) fun q => lam (extType 0) fun ext =>
  lam (U 0) fun t => lam (U 0) fun a => lam (arr a (U 0)) fun p =>
  lam (piT a fun x => localType t (app p x)) fun k =>
    let e := piT a (app p)
    let c := fun w x => fst (bin k x (lam t fun v => bin w v x))
    let b := lam (arr t e) fun w => lam a fun x => fst (c w x)
    let left := lam e fun w =>
      let h := lam a fun x => returnAt t (app p x) (app k x) (app w x)
      app (bin (bin ext a p) (app b (app (con t e) w)) w) h
    let right := lam (arr t e) fun w =>
      let u := app b w
      let m := app (con t e) u
      let h := lam t fun v =>
        app (bin (bin ext a p) u (app w v)) (lam a fun x =>
          atArg t (app p x) (snd (c w x)) v)
      app (bin (bin ext t (lam t fun _ => e)) m w) h
    bin (bin (bin q e (arr t e)) (con t e) b) left right

def piInputs := arr (qinvType 0) (arr (extType 0) (piSpec 0))

theorem piChecked : Every .empty piBody.read piInputs.read :=
  verified (t := piBody) (a := piInputs) 90 (by unfold derivable; decide +kernel)

def piProof := evaluate (shift 0 piBody.read) (qinvRule 0).read (shift 0 extProof.read)

theorem piTyped (Γ : Env) : Judges Γ piProof (piSpec 0).read := by
  have e : Judges Γ (shift 0 piBody.read)
      ((qinvType 0).read.fn ((extType 0).read.fn (piSpec 0).read)) := piChecked.closed 0 Γ
  exact (e.applyFn (qinv Γ 0)).applyFn (functionExtensionality Γ 0)

end RSTT.FlatParameters.Derivation.LocalFamilies
