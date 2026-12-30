import FlatParameters.HornCoherentOpen
import FlatParameters.DisjunctionRule
import FlatParameters.DisjunctionIntro
import TriangulatedSyntax.Shapes

/-! Open clients of the object-theory disjunction rule. -/
namespace RSTT.FlatParameters.Derivation.DisjunctionTests
open TT TT.Form TT.Induction Disjunction

def direct (i : Nat) :=
  all (U i) fun p => all (U i) fun q => arr (mere p) (arr (mere q)
    (all (U i) fun a => all (arr p a) fun f => all (arr q a) fun g =>
      arr (all p fun x => all q fun y => eq (app f x) (app g y))
        (let w := unary .trunc (binary .sum p q)
         sum (arr w a) fun h => Form.prod
           (all p fun x => all w fun z => eq (app h z) (app f x))
           (all q fun y => all w fun z => eq (app h z) (app g y)))))

example (Γ : Env) (i : Nat) : Judges Γ (eliminate i) (direct i 0) :=
  eliminateTyped Γ i

example (Γ : Env) (i : Nat) : Judges Γ (introOp i)
    (all (U i) (fun p => all (U i) fun q =>
      Form.prod (arr p (TT.disj p q)) (arr q (TT.disj p q))) 0) :=
  introTyped Γ i

def injections (p q : Expr) := Expr.bind .sigma (p.fn (.one .trunc (.two .sum p q)))
  ((q.fn (.one .trunc (.two .sum p q))).wk 0)

theorem sub_injections (s : Sub) (p q : Expr) :
    sub s (injections p q) = injections (sub s p) (sub s q) := by
  simp only [injections, sub, sub_fn, sub_wk]

-- The term also works under a lock and can take ordinary open arguments there.
example (Γ : Env) (i : Nat) (p q : Expr)
    (hp : Judges (Γ.lock .flat) p (.univ i)) (hq : Judges (Γ.lock .flat) q (.univ i)) :
    Judges (Γ.lock .flat) (evaluate (introOp i) p q)
      (.bind .sigma (p.fn (.one .trunc (.two .sum p q)))
        ((q.fn (.one .trunc (.two .sum p q))).wk 0)) := by
  have h := ((introTyped _ i).app hp).app hq
  change Judges _ _ (Expr.subst 0 q (Expr.subst 1 (p.wk 0) (injections (.var 1) (.var 0)))) at h
  rw [← sub_replace, ← sub_replace, sub_injections, sub_injections] at h
  change Judges _ _ (injections (sub (replaceAt 0 q) (p.wk 0)) q) at h
  rw [sub_replace, Expr.sub_wk] at h
  exact h


def fillTarget := all (U 0) fun a => arr (TT.segal a)
  (all (arr Form.I a) fun x => all (arr Form.I a) fun y =>
    arr (eq (app x Form.hi) (app y Form.lo))
      (sum (arr TT.simplex a) fun f =>
        let k := compose Form.I f TT.diagonal
        Form.prod
          (Form.prod
            (all Form.I fun i => eq (app f (app TT.edge01 i)) (app x i))
            (all Form.I fun i => eq (app f (app TT.edge12 i)) (app y i)))
          (Form.prod
            (eq (app k Form.lo) (app x Form.lo))
            (eq (app k Form.hi) (app y Form.hi)))))

example (Γ : Env) : Judges Γ Horn.fillWithDiagonal (fillTarget 0) :=
  Horn.fillWithDiagonalTyped Γ

section
open Horn
variable {Γ : Env} {a s x y p i : Expr}
  (ha : Judges Γ a (.univ 0)) (hs : Judges Γ s (segalType a))
  (hx : Judges Γ x a.power) (hy : Judges Γ y a.power)
  (hp : Judges Γ p (.two .ident (.two .app x (.basic .hi)) (.two .app y (.basic .lo))))

include ha hs hx hy hp

def result (a s x y p : Expr) := Expr.one .fst (Horn.extend a s x y p)

example : Judges Γ (longSide (result a s x y p)) a.power :=
  longSideTyped (triangleOf (extendTyped ha hs hx hy hp))

example (hi : Judges Γ i (.basic .interval)) :
    Judges Γ (.two .app (.one .fst (.one .fst (.one .snd (Horn.extend a s x y p)))) i)
      (.two .ident (.two .app (result a s x y p) (.two .app (TT.edge01 0) i)) (.two .app x i)) :=
  alongAt (firstOf (edgesOf (extendTyped ha hs hx hy hp))) hi

example (hi : Judges Γ i (.basic .interval)) :
    Judges Γ (.two .app (.one .snd (.one .fst (.one .snd (Horn.extend a s x y p)))) i)
      (.two .ident (.two .app (result a s x y p) (.two .app (TT.edge12 0) i)) (.two .app y i)) :=
  alongAt (secondOf (edgesOf (extendTyped ha hs hx hy hp))) hi

example : Judges Γ (.one .fst (.one .snd (.one .snd (Horn.extend a s x y p))))
    (.two .ident (.two .app (longSide (result a s x y p)) (.basic .lo))
      (.two .app x (.basic .lo))) :=
  firstOf (endsOf (extendTyped ha hs hx hy hp))

example : Judges Γ (.one .snd (.one .snd (.one .snd (Horn.extend a s x y p))))
    (.two .ident (.two .app (longSide (result a s x y p)) (.basic .hi))
      (.two .app y (.basic .hi))) :=
  secondOf (endsOf (extendTyped ha hs hx hy hp))

end

namespace Coherent

def triangleTarget :=
  all (U 0) fun a => arr (TT.segal a)
    (all (arr Form.I a) fun x => all (arr Form.I a) fun y =>
      all (eq (app x Form.hi) (app y Form.lo)) fun p =>
      sum (arr TT.simplex a) fun f =>
      sum (all Form.I fun i => eq (app f (app TT.edge01 i)) (app x i)) fun u =>
      sum (all Form.I fun j => eq (app f (app TT.edge12 j)) (app y j)) fun v =>
        let order := four (constant .orderUnique) Form.lo Form.hi
          (app (constant .botLe) Form.hi) (app (constant .leTop) Form.lo)
        let atCorner := lam (Form.le Form.lo Form.hi) fun q =>
          app f (TT.triangleAt Form.hi Form.lo q)
        let b := app f (app TT.edge01 Form.hi)
        let c := app f (app TT.edge12 Form.lo)
        eq (chain 0 a b (app x Form.hi) (app y Form.lo) (app u Form.hi) p)
          (chain 0 a b c (app y Form.lo) (ap atCorner order) (app v Form.lo)))

example (Γ : Env) : Judges Γ Seam.fill (triangleTarget 0) :=
  Seam.fillTyped Γ

def coneTarget :=
  all (U 0) fun p => all (U 0) fun q => arr (mere p) (arr (mere q)
    (arr (TT.disj p q) (all (U 0) fun a => all (arr p a) fun f => all (arr q a) fun g =>
      all (all p fun x => all q fun y => eq (app f x) (app g y)) fun h =>
      sum a fun z =>
      sum (all p fun x => eq z (app f x)) fun b =>
      sum (all q fun y => eq z (app g y)) fun c =>
      all p fun x => all q fun y =>
        eq (chain 0 a z (app f x) (app g y) (app b x) (two h x y)) (app c y))))

example (Γ : Env) : Judges Γ Seam.operation (coneTarget 0) :=
  Seam.operationTyped Γ

variable {Γ : Env} {a s x y p i : Expr}
  (ha : Judges Γ a (.univ 0)) (hs : Judges Γ s (Horn.segalType a))
  (hx : Judges Γ x a.power) (hy : Judges Γ y a.power)
  (hp : Judges Γ p (.two .ident (.two .app x (.basic .hi)) (.two .app y (.basic .lo))))

include ha hs hx hy hp

example : Judges Γ (Seam.extend a s x y p) (Seam.witness a x y p) :=
  Seam.extendTyped ha hs hx hy hp

example (hi : Judges Γ i (.basic .interval)) :
    let z := Seam.extend a s x y p
    Judges Γ (.two .app (Seam.firstPath z) i)
      (.two .ident (.two .app (Seam.triangle z) (.two .app (TT.edge01 0) i)) (.two .app x i)) :=
  Horn.alongAt (Seam.firstOf (Seam.extendTyped ha hs hx hy hp)) hi

example (hi : Judges Γ i (.basic .interval)) :
    let z := Seam.extend a s x y p
    Judges Γ (.two .app (Seam.secondPath z) i)
      (.two .ident (.two .app (Seam.triangle z) (.two .app (TT.edge12 0) i)) (.two .app y i)) :=
  Horn.alongAt (Seam.secondOf (Seam.extendTyped ha hs hx hy hp)) hi

example :
    let z := Seam.extend a s x y p
    Judges Γ (Seam.cornerPath z)
      (Seam.exchange a x y p (Seam.triangle z) (Seam.firstPath z) (Seam.secondPath z)) :=
  Seam.cornerOf (Seam.extendTyped ha hs hx hy hp)

end Coherent
end RSTT.FlatParameters.Derivation.DisjunctionTests
