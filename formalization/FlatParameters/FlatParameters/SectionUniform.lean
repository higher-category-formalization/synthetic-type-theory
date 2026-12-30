import FlatParameters.SectionMarkedRows
import FlatParameters.MatchingDiagonal

namespace RSTT.FlatParameters.Derivation.SectionProduct
open TT TT.Form TT.Induction Disjunction Distribute
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

open RelativeGluing (orth arrow rows)
open MarkDistribution (mark)
open Promotion.DiagramTest (P localInput)
def marked (b r w a f : Form) := lam b fun z =>
  mark (app w z) (app a (app r z)) (app f (app r z))
def ensure (a b j r w p : Form) := all (arrow a) fun d => all (rows a d) fun f =>
  arr (two p d f) (orth a b j (marked b r w d f))
def recover (a b j r w p : Form) := all (arrow a) fun d => all (rows a d) fun f =>
  arr (orth a b j (marked b r w d f)) (two p d f)
def productWith (a p : Form) :=
  all (U 0) fun t => all (arr a (arrow t)) fun d => all (values a t d) fun x =>
    arr (all t fun i => two p (column a d i) (column a x i))
        (two p (product a t d) x)
def sites (k : Disjunction.Binder) (body : Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun a => k (U 0) fun b => k (arr a b) fun j =>
  k (arr b a) fun r => k (arrow b) fun w => k (localInput a) (body a b j r w)
def uniform := sites all fun a b j r w p =>
  arr (ensure a b j r w p) (arr (recover a b j r w p) (productWith a p))
def uniformBody := lam test fun h =>
  sites lam fun a b j r w p =>
    lam (ensure a b j r w p) fun encode => lam (recover a b j r w p) fun decode =>
    lam (U 0) fun t => lam (arr a (arrow t)) fun d => lam (values a t d) fun x =>
    lam (all t fun i => two p (column a d i) (column a x i)) fun l =>
      let q := lam t fun i => three encode (column a d i) (column a x i) (app l i)
      let given := six h a b j t (lam b fun z => app d (app r z)) w
      let expanded := lam b fun z => app x (app r z)
      three decode (product a t d) x (two given expanded q)
def uniformArgs := arr test uniform
theorem uniformBodyChecked : Every .empty (uniformBody 0) (uniformArgs 0) :=
  validate (by unfold accepts; decide +kernel)


def uniformOp := Expr.two .app (uniformBody 0) op
theorem uniformTyped (Γ : Env) : Judges Γ uniformOp (uniform 0) := by
  have h : Judges Γ (uniformBody 0) (uniformArgs 0) := uniformBodyChecked.closed 0 Γ
  exact h.app (testTyped Γ)
end RSTT.FlatParameters.Derivation.SectionProduct
