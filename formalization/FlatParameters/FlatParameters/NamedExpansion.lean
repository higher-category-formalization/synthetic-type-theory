import FlatParameters.NamedTriples

namespace RSTT.FlatParameters.Derivation.NamedArrows
open TT
set_option maxRecDepth 35000
set_option maxHeartbeats 5900000
set_option pp.maxSteps 1000


namespace Expansion
variable {Γ : Env} {y t w : Expr}
def edges (y : Expr) := Products.pairOf y y
def ops (y : Expr) := y.fn (y.fn (.univ 1))
def value (t p : Expr) := evaluate t (.one .fst p) (.one .snd p)
def rel (y t : Expr) := Expr.bind .lam (edges y) (value (t.wk 0) (.var 0))
def space (y t : Expr) := Display.total (edges y) (rel y t)
def again (y t w : Expr) := Expr.pack (space y t) (repack (edges y) (.one .fst w)) (.one .snd w)
def result (y t : Expr) := Expr.bind .pi (space y t)
  (.two .ident (again (y.wk 0) (t.wk 0) (.var 0)) (.var 0))
def rule (y : Expr) := Expr.bind .pi (ops y) (result (y.wk 0) (.var 0))

theorem sub_rel (s : Sub) (y t : Expr) : sub s (rel y t) = rel (sub s y) (sub s t) := by
  simp only [rel,value,edges,evaluate,sub,Products.sub_pairOf,sub_wk]; rfl
theorem sub_space (s : Sub) (y t : Expr) : sub s (space y t) = space (sub s y) (sub s t) := by
  simp only [space,Display.sub_total,edges,Products.sub_pairOf,sub_rel]
theorem sub_again (s : Sub) (y t w : Expr) : sub s (again y t w) =
    again (sub s y) (sub s t) (sub s w) := by
  simp only [again,repack,edges,Products.sub_pairOf,sub,sub_space]
theorem sub_result (s : Sub) (y t : Expr) : sub s (result y t) = result (sub s y) (sub s t) := by
  simp only [result,sub,sub_again,sub_space,sub_wk]; rfl
theorem sub_rule (s : Sub) (y : Expr) : sub s (rule y) = rule (sub s y) := by
  simp only [rule,ops,sub,sub_fn,sub_result,sub_wk]; rfl

theorem eta (hy : Judges Γ y (.univ 1)) (ht : Judges Γ t (ops y))
    (hw : Judges Γ w (space y t)) :
    ∃ e, Judges Γ e (.two .ident (again y t w) w) := by
  have z : Judges Γ (shift 1 Triples.prove.read) (.bind .pi (.univ 1) (rule (.var 0))) :=
    Triples.proveChecked.closed 1 Γ
  have a := z.app hy
  rw [← sub_replace,sub_rule] at a
  change Judges Γ _ (rule y) at a
  have b := a.app ht
  rw [← sub_replace,sub_result,sub_replace,Expr.sub_wk] at b
  change Judges Γ _ (result y t) at b
  have c := b.app hw
  rw [← sub_replace,sub,sub_again,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk] at c
  exact ⟨_,c⟩
end Expansion

end RSTT.FlatParameters.Derivation.NamedArrows
