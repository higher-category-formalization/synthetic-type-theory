import FlatParameters.NamedIssue

namespace RSTT.FlatParameters.Derivation.NamedArrows
open TT
set_option maxRecDepth 35000
set_option maxHeartbeats 5900000
set_option pp.maxSteps 1000

open Diagram38.Interval (X xTyped)
open Diagram38.Fibers (ends endsTyped pair pairTyped q qTyped qBeta atTarget targetEnds)
open RelativeGluing (Map sub_Map)
open Diagram38 (RTyped R source dest arrow)
variable {Γ : Env} {u v z w h r e a b : Expr}
open Diagram38.Change (move moveTyped moveRefl moveCongr sub_move recordPath)
open Diagram38 (targetTyped recordOf dataOf sourceTyped destTyped arrowTyped)

theorem Issued.subst (k : Issued r u v h) (s : Sub) :
    Issued (sub s r) (sub s u) (sub s v) (sub s h) := by
  have p := k.edge.subst s
  have l := k.first.subst s
  have j := k.last.subst s
  rw [sub_triple] at p
  simp only [src,dst,sub,sub_D] at l j
  exact ⟨p,k.left.subst s,k.right.subst s,l,j⟩
theorem Issued.pre (k : Issued r u v h) {d : Expr} (p : Conv d r) : Issued d u v h :=
  ⟨.trans (.one p) k.edge,
   .trans (.one (.one (.one p))) k.left, .trans (.one (.one (.one (.one p)))) k.right,
   .trans (.one (.one (.one p))) k.first, .trans (.one (.one (.one (.one p)))) k.last⟩

def Reads (f : Expr) := ∀ w, Issued (.two .app f w)
  (.one .fst (.one .fst w)) (.one .snd (.one .fst w)) (.one .snd w)

theorem build (Γ : Env) : ∃ f, Judges Γ f (V.fn W) ∧ Reads (f.wk 0) := by
  have hw := Judges.here (Γ:=Γ) (a:=V)
  rw [Expr.closed_wk _ 0 (vTyped .empty).scope] at hw
  have z : Judges (Γ.bind V) (.one .fst (.var 0)) (ends X) := hw.fst
  obtain ⟨r,hr,k⟩ := issue z.fst (Categories.tailTyped z) (valueTyped hw)
  refine ⟨.bind .lam V r,?_,?_⟩
  · rw [Expr.fn,Expr.closed_wk _ 0 (wTyped .empty).scope]
    exact .lam (vTyped Γ) hr
  · intro w
    rw [wk_subst,sub]
    have q := (k.subst (lift (fun i => .var (i+1)))).subst (replaceAt 0 w)
    apply q.pre
    rw [sub_replace]
    exact .beta

end RSTT.FlatParameters.Derivation.NamedArrows
