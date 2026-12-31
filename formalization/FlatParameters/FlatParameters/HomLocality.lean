import FlatParameters.HomNullity
import FlatParameters.StartCancel

/-! Interval locality of the hom types of a Segal type. In U₁ we
require a small retract presentation of each path type, used only to
glue the boundary of the square. In U₀ we construct it by identity. -/
namespace RSTT.FlatParameters.Derivation.HomLocality
open TT
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 3000

namespace Transfer
open TT.Form TT.Induction Disjunction Nullity

def inject (n : Nat) := all (U n) fun x => all (U n) fun y =>
  all (arr x y) fun f => arr (isEquiv x y f)
    (all x fun a => all x fun b => arr (eq (app f a) (app f b)) (eq a b))
def along (n : Nat) := all (U 0) fun i => all i fun b => all i fun e =>
  all (U n) fun x => all (U n) fun y =>
    arr (Form.sum (arr x y) (isEquiv x y)) (arr (compareAt i b e y) (compareAt i b e x))
def via (n : Nat) := lam (inject n) fun cancel =>
  lam (U 0) fun i => lam i fun b => lam i fun e =>
  lam (U n) fun x => lam (U n) fun y => lam (Form.sum (arr x y) (isEquiv x y)) fun w =>
  lam (compareAt i b e y) fun h => lam (arr i x) fun q =>
    let r := lam i fun t => app (fst w) (app q t)
    app (six cancel x y (fst w) (snd w) (app q b) (app q e)) (app h r)
def inputs (n : Nat) := arr (inject n) (along n)
theorem viaChecked0 : Every .empty (via 0 0) (inputs 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem viaChecked1 : Every .empty (via 1 0) (inputs 1 0) :=
  validate (by unfold accepts; decide +kernel)

def pull (n : Nat) := Expr.two .app (via n 0) (shift n (Factor.Start.injBody 0).read)
theorem pullTyped (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1) :
    Judges Γ (pull n) (along n 0) := by
  have v : Judges Γ (via n 0) ((inject n 0).fn (along n 0)) := by
    rcases hn with rfl | rfl
    · exact viaChecked0.closed 0 Γ
    · exact viaChecked1.closed 0 Γ
  have p : Judges Γ (shift n (Factor.Start.injBody 0).read) (inject n 0) :=
    Factor.Start.injBodyTyped.closed n Γ
  exact v.applyFn p

def mapType (x y : Expr) := (equivType x y).fn ((ends y).fn (ends x))
def source (n : Nat) (x : Expr) := Expr.bind .pi (.univ n) (mapType (x.wk 0) (.var 0))
theorem sub_mapType (σ : Sub) (x y : Expr) :
    sub σ (mapType x y) = mapType (sub σ x) (sub σ y) := by
  simp only [mapType,sub_fn,sub_ends,sub_equivType]
theorem sub_source (σ : Sub) (n : Nat) (x : Expr) :
    sub σ (source n x) = source n (sub σ x) := by
  simp only [source,sub,sub_mapType,sub_wk]; rfl

def core (n : Nat) := Expr.two .app (evaluate (pull n) (.basic .interval) (.basic .lo)) (.basic .hi)
theorem coreTyped (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1) :
    Judges Γ (core n) (.bind .pi (.univ n) (source n (.var 0))) :=
  (((pullTyped Γ n hn).app (.basic .interval)).app (.basic .lo)).app (.basic .hi)
def op (n : Nat) (x y w h : Expr) := evaluate (evaluate (core n) x y) w h
theorem typed {Γ : Env} {n : Nat} {x y w h : Expr} (hn : n = 0 ∨ n = 1)
    (hx : Judges Γ x (.univ n)) (hy : Judges Γ y (.univ n))
    (hw : Judges Γ w (equivType x y)) (hh : Judges Γ h (ends y)) :
    Judges Γ (op n x y w h) (ends x) := by
  have u := (coreTyped Γ n hn).app hx
  rw [← sub_replace,sub_source] at u
  change Judges Γ _ (source n x) at u
  have v := u.app hy
  rw [← sub_replace,sub_mapType,sub_replace,Expr.sub_wk] at v
  exact (v.applyFn hw).applyFn hh

end Transfer

open HomEndpoints (joint separate)
variable {Γ : Env} {n : Nat} {t c s a b : Expr}

def separateOp (n : Nat) (t c s a b : Expr) :=
  evaluate (Nullity.op n) (separate t a b) (Square.endsOp n t c s a b)

def jointOp (n : Nat) (t c s a b : Expr) :=
  let x := joint t a b
  evaluate (Nullity.op n) x (Transfer.op n x (separate t a b)
    (HomEndpoints.comparison n t a b) (Square.endsOp n t c s a b))

theorem separateTyped (hn : n = 0 ∨ n = 1)
    (ht : Judges Γ t (.univ n)) (hc : Judges Γ c (codes t))
    (hs : Judges Γ s (Horn.segalType t)) (ha : Judges Γ a t) (hb : Judges Γ b t) :
    Judges Γ (separateOp n t c s a b) (localType (separate t a b)) :=
  ofEnds hn (HomEndpoints.separateTyped ht ha hb) (Square.endsTyped hn ht hc hs ha hb)

theorem jointTyped (hn : n = 0 ∨ n = 1)
    (ht : Judges Γ t (.univ n)) (hc : Judges Γ c (codes t))
    (hs : Judges Γ s (Horn.segalType t)) (ha : Judges Γ a t) (hb : Judges Γ b t) :
    Judges Γ (jointOp n t c s a b) (localType (joint t a b)) :=
  let hx := HomEndpoints.jointTyped ht ha hb
  ofEnds hn hx (Transfer.typed hn hx (HomEndpoints.separateTyped ht ha hb)
    (HomEndpoints.comparisonTyped ht ha hb) (Square.endsTyped hn ht hc hs ha hb))

def small (t : Expr) := Expr.two .app (Grid.trivial 0) t
theorem smallTyped (ht : Judges Γ t (.univ 0)) : Judges Γ (small t) (codes t) := by
  have h : Judges Γ (Grid.trivial 0) (.bind .pi (.univ 0) (codes (.var 0))) :=
    Grid.trivialChecked.closed 0 Γ
  have k := h.app ht
  rw [← sub_replace,sub_codes] at k
  exact k
theorem jointSmall (ht : Judges Γ t (.univ 0))
    (hs : Judges Γ s (Horn.segalType t)) (ha : Judges Γ a t) (hb : Judges Γ b t) :
    Judges Γ (jointOp 0 t (small t) s a b) (localType (joint t a b)) :=
  jointTyped (.inl rfl) ht (smallTyped ht) hs ha hb

end RSTT.FlatParameters.Derivation.HomLocality
