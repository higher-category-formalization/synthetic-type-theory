import FlatParameters.SectionParts

namespace RSTT.FlatParameters.Derivation.SectionProduct
open TT TT.Form TT.Induction Disjunction Distribute
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

open GlueLift (marks unique)
open RelativeGluing (rows arrow)
def reselect (i b a p r : Form) :=
  arr (all (rows i a) fun v => arr (app r v) (app p v))
    (arr (GlueLift.select i b a r) (GlueLift.select i b a p))
def strengthen (i b a p r : Form) :=
  arr (all (rows i a) fun v => arr (app r v) (app p v))
    (arr (GlueLift.select i b a r) (arr (unique i b a p)
      (all (rows i a) fun v => arr (app p v) (app r v))))
def abstractData (k : Disjunction.Binder) (body : Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k (arrow i) fun a =>
  k (arr (rows i a) (U 0)) fun p => k (arr (rows i a) (U 0)) (body i b a p)
def attach (i b a p u w x : Form) :=
  let v := fst (app w x)
  let g := Form.prod (eq (app v b) x) (app p v)
  pair (marks i b a p x) v (pair g (fst (snd (app w x))) (two u v (snd (snd (app w x)))))
def weakRule := abstractData all reselect
def strongRule := abstractData all strengthen
def weakBody := abstractData lam fun i b a p r =>
  lam (all (rows i a) fun v => arr (app r v) (app p v)) fun u =>
  lam (GlueLift.select i b a r) fun w => lam (app a b) (attach i b a p u w)
def strongBody := abstractData lam fun i b a p r =>
  lam (all (rows i a) fun v => arr (app r v) (app p v)) fun u =>
  lam (GlueLift.select i b a r) fun w => lam (unique i b a p) fun k =>
  lam (rows i a) fun v => lam (app p v) fun h =>
    let x := app v b
    let s := marks i b a p x
    let c := attach i b a p u w x
    let t := pair s v (pair (Form.prod (eq x x) (app p v)) (refl x) h)
    carry 0 s (lam s fun z => app r (fst z)) c (snd (snd (app w x))) t (three k x c t)
theorem weakBodyChecked : Every .empty (weakBody 0) (weakRule 0) :=
  validate (by unfold accepts; decide +kernel)

theorem strongBodyChecked : Every .empty (strongBody 0) (strongRule 0) :=
  validate (by unfold accepts; decide +kernel)



end RSTT.FlatParameters.Derivation.SectionProduct
