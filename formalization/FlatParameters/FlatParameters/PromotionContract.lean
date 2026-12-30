import FlatParameters.PromotionSlide

/-! Repackage the prescribed boundary and apply the labeled fiber contraction. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Restricted
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

def coveredBy (s g k l r q w : Script) :=
  sectionOn (rim s g k l) r (sideLabels s g k l q) (extendAt s g k l w)

def packData (n : Nat) (bind : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script → Script → Script → Script → Script →
      Script) :=
  bind (U n) fun a => bind (U n) fun s => bind (U n) fun g =>
  bind (arr s a) fun p => bind (arr g a) fun l => bind (U n) fun t =>
  bind (arr t (rim s g p l)) fun r => bind (arr s (U n)) fun q => bind (arr g t) (k a s g p l t r q)

def rebuild (s g k l z : Script) := corner s g k l (fst z) (fst (snd z)) (snd (snd z))
def etaType (n : Nat) := piT (U n) fun a => piT (U n) fun s => piT (U n) fun g =>
  piT (arr s a) fun k => piT (arr g a) fun l =>
  piT (rim s g k l) fun z => path (rebuild s g k l z) z

def restore (n : Nat) := lam (U n) fun a => lam (U n) fun s => lam (U n) fun g =>
  lam (arr s a) fun k => lam (arr g a) fun l =>
    let b := rim s g k l
    let law := fun z => path (rebuild s g k l z) z
    lam b fun z => split z (lam b law) (lam s fun y =>
      let d := other g k l y
      lam d fun e => split e (lam d fun m => law (pair b y m))
        (lam g fun x => lam (path (app k y) (app l x)) fun p => refl (corner s g k l y x p)))

theorem restoreChecked : Every .empty (restore 0).read (etaType 0).read :=
  verified (t := restore 0) (a := etaType 0) 76 (by unfold derivable; decide +kernel)

def pack (n : Nat) := lam (etaType n) fun repack => packData n lam fun a s g k l _ r q w =>
  lam (allSides s g k l r q w) fun op =>
    let b := rim s g k l
    lam b fun z => lam (app q (fst z)) fun d =>
      let y := fst z
      let x := fst (snd z)
      let u := bin (bin op y x) (snd (snd z)) d
      let v := bin (bin (bin repack a s) g k) l z
      joinPath n b (app r (app w x)) (rebuild s g k l z) z u v

def packType (n : Nat) := packData n piT fun _ s g k l _ r q w =>
  arr (allSides s g k l r q w) (coveredBy s g k l r q w)

def packArgs (n : Nat) := arr (etaType n) (packType n)
theorem packChecked : Every .empty (pack 0).read (packArgs 0).read :=
  verified (t := pack 0) (a := packArgs 0) 82 (by unfold derivable; decide +kernel)

def assemble (n : Nat) := lam (slideType n) fun shift => lam (packType n) fun convert =>
  hypotheses n lam fun a s g k l f t r q h u p v w =>
  lam (solves a s g k l f r w) fun c =>
    let op := app (bin (bin (bin (bin (bin (bin (bin shift a s) g k) l f) t r) q h) u p) v w) c
    bin (bin (bin (bin (bin convert a s) g k) l t) r q) w op
def assembleType (n : Nat) := hypotheses n piT fun a s g k l f _ r q _ _ _ _ w =>
  arr (solves a s g k l f r w) (coveredBy s g k l r q w)
def assembleArgs (n : Nat) := arr (slideType n) (arr (packType n) (assembleType n))
theorem assembleChecked : Every .empty (assemble 0).read (assembleArgs 0).read :=
  verified (t := assemble 0) (a := assembleArgs 0) 98 (by unfold derivable; decide +kernel)

def assembleOp := bin (assemble 0) (slide 0) (app (pack 0) (restore 0))
theorem assembleReady : Every .empty assembleOp.read (assembleType 0).read :=
  (assembleChecked.app slideChecked).app (packChecked.app restoreChecked)

def restored (t r q w : Script) :=
  piT t fun z => arr (app q (fst (app r z))) (path (app w (fst (snd (app r z)))) z)
def overLocal (s g k l t r q : Script) := piT s fun y => arr (app q y)
  (piT g fun z => piT (path (app k y) (app l z)) fun p => contr (fiberT t r (corner s g k l y z p)))

def contract (n : Nat) := lam (fiberLaw n) fun take => lam (assembleType n) fun pack =>
  hypotheses n lam fun a s g k l f t r q h u p v w =>
  lam (solves a s g k l f r w) fun c => lam (restored t r q w) fun back =>
    let b := rim s g k l
    let op := app (bin (bin (bin (bin (bin (bin (bin pack a s) g k) l f) t r) q h) u p) v w) c
    let e := bin (bin take t b) r (sideLabels s g k l q)
    let z := bin e (lam b fun y => app h (fst y)) (extendAt s g k l w)
    let atLabel := bin z op back
    lam s fun y => lam (app q y) fun d => lam g fun j => lam (path (app k y) (app l j)) fun m =>
      bin atLabel (corner s g k l y j m) d

def contractType (n : Nat) := hypotheses n piT fun a s g k l f t r q _ _ _ _ w =>
  arr (solves a s g k l f r w) (arr (restored t r q w) (overLocal s g k l t r q))
def contractArgs (n : Nat) := arr (fiberLaw n) (arr (assembleType n) (contractType n))

theorem contractChecked : Every .empty (contract 0).read (contractArgs 0).read :=
  verified (t := contract 0) (a := contractArgs 0) 106 (by unfold derivable; decide +kernel)

def contractOp := evaluate (contract 0).read reflectOp assembleOp.read
theorem contractTyped (Γ : Env) : Judges Γ contractOp (contractType 0).read := by
  have h : Judges Γ (contract 0).read (contractArgs 0).read := contractChecked.closed 0 Γ
  exact (h.app (reflectReady Γ)).app (assembleReady.closed 0 Γ)

end RSTT.FlatParameters.Derivation.Promotion.Restricted
