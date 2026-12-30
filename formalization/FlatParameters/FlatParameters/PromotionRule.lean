import FlatParameters.PromotionContract
import FlatParameters.PromotionLocalSide

/-! The fiber criterion written in the same object syntax as the square. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Extension
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 27000
set_option maxHeartbeats 5300000

def tag (s k q x : Form) :=
  Form.sum s fun f => Form.prod (eq (app k f) x) (app q f)
def uniqueSide (a s k q : Form) :=
  all a fun x => mere (tag s k q x)
def sectionLaw (a s g k l f r w : Form) :=
  all a fun x => all g fun z => all (eq (app k (app f x)) (app l z)) fun p =>
    eq (app r (app w z)) (record s g k l (app f x) z p)
def recovers (t r q w : Form) :=
  all t fun z => arr (app q (fst (app r z))) (eq (app w (fst (snd (app r z)))) z)
def conclusion (s g k l t r q : Form) := all s fun y => arr (app q y)
  (all g fun z => all (eq (app k y) (app l z)) fun p =>
    contr (Form.fiber t r (record s g k l y z p)))

def rule := all (U 0) fun a => all (U 0) fun s => all (U 0) fun g =>
  all (arr s a) fun k => all (arr g a) fun l => all (arr a s) fun f =>
  all (U 0) fun t => all (arr t (edges s g k l)) fun r =>
  all (arr s (U 0)) fun q =>
  all (all s fun y => mere (app q y)) fun _ =>
  all (uniqueSide a s k q) fun _ =>
  all (all a fun x => eq (app (compose a k f) x) x) fun _ =>
  all (all a fun x => app q (app f x)) fun _ =>
  all (arr g t) fun w => arr (sectionLaw a s g k l f r w)
   (arr (recovers t r q w) (conclusion s g k l t r q))

theorem ruleTyped (Γ : Env) : Judges Γ Restricted.contractOp (rule 0) :=
  Restricted.contractTyped Γ

end RSTT.FlatParameters.Derivation.Promotion.Extension
