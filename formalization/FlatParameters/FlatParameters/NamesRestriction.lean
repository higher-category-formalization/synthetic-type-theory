import FlatParameters.CocartPull

/-! Pull all four conditions, including the chosen lifts, along
a map of bases which need not belong to the same universe. -/
namespace RSTT.FlatParameters.Derivation.SmallNames
open TT Products Transpose LICS.Mode
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000
variable {Γ : Env} {n m : Nat} {x y f a p : Expr}

open Categories (pointSimp pointRezk coherent diagrams dataOf four)

theorem fourTyped (hx : Judges Γ x (.univ n)) (ha : Judges Γ a (x.fn (.univ 0))) :
    Judges Γ (four x a) (.univ n) := by
  have s := testedTyped 0 hx (Categories.simplicialTyped Γ) ha
  have r := testedTyped 0 hx (Categories.rezkTyped Γ) ha
  have i := testedTyped 2 hx (Categories.squareTyped Γ) ha
  have u := testedTyped 1 hx (Categories.liftsTyped Γ) ha
  have h := sameTyped s (sameTyped r (sameTyped i u))
  rw [Nat.max_zero] at h
  exact h

theorem sub_four (s : Sub) (x a : Expr) :
    sub s (four x a) = four (sub s x) (sub s a) := by
  simp only [four,dataOf,diagrams,pointSimp,pointRezk,Categories.inner,coherent,
    tested,Display.sub_sections,sub_pairOf,sub_cubes,sub_act,
    constSub s (Categories.simplicialTyped .empty),constSub s (Categories.rezkTyped .empty),
    constSub s (Categories.squareTyped .empty),constSub s (Categories.liftsTyped .empty)]

theorem wk_four (x a : Expr) : (four x a).wk 0 = four (x.wk 0) (a.wk 0) := by
  simp only [wk_subst,sub_four]

open Cocart (restrict restrictTyped put putTyped)

def send (y f a p : Expr) :=
  let b := after y a f
  let q := Expr.one .snd p
  let d := Expr.one .snd q
  let t := put (Categories.inner y b) (coherent y b)
    (restrict 2 y f (.one .fst d)) (restrict 1 y f (.one .snd d))
  let w := put (pointRezk y b) (diagrams y b) (restrict 0 y f (.one .fst q)) t
  put (pointSimp y b) (dataOf y b) (restrict 0 y f (.one .fst p)) w

theorem sendTyped (hx : Judges Γ x (.univ n)) (hy : Judges Γ y (.univ m))
    (hf : Judges Γ f (y.fn x)) (ha : Judges Γ a (x.fn (.univ 0)))
    (hp : Judges Γ p (four x a)) :
    Judges Γ (send y f a p) (four y (after y a f)) := by
  have k := Categories.tailTyped hp
  have e := Categories.tailTyped k
  have s := restrictTyped 0 hy hx hf ha (Categories.simplicialTyped _) hp.fst
  have r := restrictTyped 0 hy hx hf ha (Categories.rezkTyped _) k.fst
  have i := restrictTyped 2 hy hx hf ha (Categories.squareTyped _) e.fst
  have l := restrictTyped 1 hy hx hf ha (Categories.liftsTyped _) (Categories.tailTyped e)
  have hb := hy.after ha hf
  have hi := testedTyped 2 hy (Categories.squareTyped Γ) hb
  have hl := testedTyped 1 hy (Categories.liftsTyped Γ) hb
  have hr := testedTyped 0 hy (Categories.rezkTyped Γ) hb
  have hs := testedTyped 0 hy (Categories.simplicialTyped Γ) hb
  exact putTyped hs (sameTyped hr (sameTyped hi hl)) s
    (putTyped hr (sameTyped hi hl) r (putTyped hi hl i l))

def pull (x y f a : Expr) :=
  Expr.bind .lam (four x a) (send (y.wk 0) (f.wk 0) (a.wk 0) (.var 0))

theorem pullTyped (hx : Judges Γ x (.univ n)) (hy : Judges Γ y (.univ m))
    (hf : Judges Γ f (y.fn x)) (ha : Judges Γ a (x.fn (.univ 0))) :
    Judges Γ (pull x y f a) ((four x a).fn (four y (after y a f))) := by
  have u := Judges.here (Γ:=Γ) (a:=four x a)
  rw [wk_four] at u
  rw [Expr.fn,wk_four,wk_after]
  exact .lam (fourTyped hx ha)
    (sendTyped (hx.wk _) (hy.wk _) (hf.wkFn _) (ha.wkFn _) u)

end RSTT.FlatParameters.Derivation.SmallNames
