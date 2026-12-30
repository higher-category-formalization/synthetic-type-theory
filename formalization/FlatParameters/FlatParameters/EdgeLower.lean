import FlatParameters.EdgeClip

/-! At height j the extra triangle parameter u is bounded by j.
Extend it to a full interval by clipping to u ∧ j. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

open Horn (ord lowerBound)
open GluingHorn (set op symmetric)
open Relative.Lattice (assoc)

def marks (i b : Form) := lam i fun u => eq u b
def lower (i m j : Form) := lam i fun u => ord m u j
def parameter (i b m j a x : Form) := all i fun u => arr (ord m u j) (mark (eq u b) a x)
def repeated (i b j a x : Form) := all i fun u => nested (eq j b) (eq u b) a x
def retraction (i b m : Form) := all i fun j => all (U 0) fun a => all a fun x =>
  retract (parameter i b m j a x) (repeated i b j a x)
def setup (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k (op i) fun m => k (set i) fun u =>
  k (lowerBound i b m) fun v => k (symmetric i m) fun c => k (assoc i m) fun a =>
  k (all i fun x => ord m x x) (body i b m u v c a)

def atHeight := setup all fun i b m _ _ _ _ _ => retraction i b m
def lowerBody := lam GluingHorn.boundType fun low => lam relay fun trans =>
  lam nestRule fun nest => lam clipRule fun clip =>
  setup lam fun i b m u v c s d =>
  lam i fun j => lam (U 0) fun a => lam a fun x =>
    let w := marks i b
    let r := lower i m j
    let z := eq j b
    let p := lam i fun l => two u l b
    let q := lam i fun l => two u (two m l j) l
    let f := lam i fun l => two m l j
    let h := lam i fun l => chain 0 i (two m (two m l j) j)
      (two m l (two m j j)) (two m l j) (three s l j j) (ap (app m l) (app d j))
    let e := lam i fun l => lam (ord m l j) id
    let t := lam i fun l => lam (eq l b) fun path => chain 0 i (app f l) (app f b) b
      (ap f path) (app v j)
    let order := lam i fun l => two (five low i b m v c) l j
    let here := two (six nest i w r p z order) a x
    let thenClip := five (six clip i w r p q f) h e t (mark z a x) (origin z a x)
    let mid := partialMarks i w r (mark z a x) (origin z a x)
    five trans (parameter i b m j a x) mid (repeated i b j a x) here thenClip

def lowerArgs := arr GluingHorn.boundType (arr relay (arr nestRule (arr clipRule atHeight)))
theorem lowerChecked : Every .empty (lowerBody 0) (lowerArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def lowerOp := evaluate (evaluate (lowerBody 0) (GluingHorn.bound 0) (relayBody 0)) nestOp clipOp
theorem lowerReady : Every .empty lowerOp (atHeight 0) :=
  (((lowerChecked.app GluingHorn.boundChecked).app relayReady).app nestReady).app clipReady

def meet := constant .meet
def lowerAt := evaluate (evaluate (evaluate (evaluate lowerOp (I 0) (lo 0)) (meet 0)
  (.basic .intervalSet)) (.basic .botLe) (.basic .meetComm)) (.basic .meetAssoc) (.basic .leSelf)
theorem lowerAtTyped (Γ : Env) : Judges Γ lowerAt (retraction I lo meet 0) := by
  have h : Judges Γ lowerOp (atHeight 0) := lowerReady.closed 0 Γ
  exact (((((((h.app (.basic .interval)).app (.basic .lo)).app (.basic .meet)).app
    (.basic .intervalSet)).app (.basic .botLe)).app (.basic .meetComm)).app
    (.basic .meetAssoc)).app (.basic .leSelf)

end RSTT.FlatParameters.Derivation.EdgeComposition
