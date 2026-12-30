import FlatParameters.RelativeInd

/-! Induction on a dependent homotopy. The pointwise homotopy is
part of the motive. The coherence at a chosen point is not erased. -/
namespace RSTT.FlatParameters.Derivation.ShortSeam
open TT TT.Form TT.Induction Disjunction Horn
open Relative (links)
set_option maxRecDepth 24000
set_option maxHeartbeats 4600000

def sides (bind : Disjunction.Binder) (body : Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun i => bind (arr i (U 0)) fun a =>
    let d := Induction.sections i a
    bind (all d fun f => all d fun g => arr (links i f g) (U 0)) fun m =>
    bind (all d fun f => three m f f (Relative.pointed i f)) fun k =>
    bind d fun f => bind d (body i a m k f)

def homElim :=
  lam Relative.strong fun h => lam Seam.descentType fun b =>
  sides lam fun i a m k f g =>
    let t := Induction.sections i a
    let ev := Relative.pointwise i a f
    let c := lam t fun z => lam (eq f z) fun p => three m f z (app (ev z) p)
    let d := lam (eq f g) fun p => induction 0 t f c (app k f) g p
    six b (eq f g) (links i f g) (ev g) (four h i a f g) (two m f g) d

def homInd := sides all fun i _ m _ f g => all (links i f g) (three m f g)

theorem homChecked : Every .empty (homElim 0)
    (arr Relative.strong (arr Seam.descentType homInd) 0) :=
  validate (by unfold accepts; decide +kernel)

def op := evaluate (homElim 0) strongProof.read (Seam.descent 0)
theorem ready : Every .empty op (homInd 0) :=
  (homChecked.app Relative.strongChecked).app Seam.descentChecked

end RSTT.FlatParameters.Derivation.ShortSeam
