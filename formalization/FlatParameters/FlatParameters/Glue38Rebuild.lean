import FlatParameters.Diagram38Typing

/-! Recover the gluing family from a single arrow record. Its action on identity types is the action of an ordinary internal function. -/
namespace RSTT.FlatParameters.Derivation
open TT
open RelativeGluing (Product Map Glue sub_Map sub_Product sub_Glue productTyped)
set_option maxRecDepth 33000
set_option maxHeartbeats 4200000
set_option pp.maxSteps 1000
namespace Diagram38
open Glue36.Applied (args)
def rebuild (x r : Expr) := Glue x (source x r) (dest x r) (arrow x r)
def rebuilding (x : Expr) := Expr.bind .lam (x.fn arrowType) (rebuild (x.wk 0) (.var 0))
def rebuildPath (x p : Expr) := Expr.two .ap (rebuilding x) p

theorem sub_rebuild (s : Sub) (x r : Expr) :
    sub s (rebuild x r) = rebuild (sub s x) (sub s r) := by
  simp only [rebuild,sub_Glue,sub_source,sub_dest,sub_arrow]
theorem sub_rebuilding (s : Sub) (x : Expr) :
    sub s (rebuilding x) = rebuilding (sub s x) := by
  simp only [rebuilding,sub,sub_fn,sub_rebuild,sub_wk]
  rfl
theorem sub_rebuildPath (s : Sub) (x p : Expr) :
    sub s (rebuildPath x p) = rebuildPath (sub s x) (sub s p) := by
  rw [rebuildPath,sub,sub_rebuilding]
  rfl

theorem rebuildBeta (x r : Expr) :
    Conv (.two .app (rebuilding x) r) (rebuild x r) := by
  apply Conv.trans .beta
  rw [← sub_replace,sub_rebuild,sub_replace,Expr.sub_wk]
  exact .refl _

theorem glueCongr {x f g h f' g' h' : Expr} (a : Conv f f') (b : Conv g g') (c : Conv h h') :
    Conv (Glue x f g h) (Glue x f' g' h') := by
  let t := Glue (.var 3) (.var 2) (.var 1) (.var 0)
  let graph := fun u v w => Transpose.add (Glue36.Applied.args x u v) w
  have p : Conv (sub (graph f g h) t) (sub (graph f' g' h') t) := by
    apply convSub
    intro i
    match i with
    | 0 => exact c
    | 1 => exact b
    | 2 => exact a
    | _+3 => exact .refl _
  unfold t at p
  rw [sub_Glue,sub_Glue] at p
  exact p

theorem rebuildDecode (x a w : Expr) :
    Conv (rebuild x (decode x a w)) (Glue36.Applied.B (args x a w)) := by
  rw [Glue36.Applied.bundle_eq]
  exact glueCongr (sourceBeta x a w) (destBeta x a w) (arrowBeta x a w)

variable {Γ : Env} {x r r' p : Expr} {n : Nat}
theorem rebuildTyped (hx : Judges Γ x (.univ n)) (hr : Judges Γ r (x.fn arrowType)) :
    Judges Γ (rebuild x r) ((Product x).fn (.univ 0)) :=
  RelativeGluing.glueTyped hx (sourceTyped hx hr) (destTyped hx hr) (arrowTyped hx hr)
theorem rebuildingTyped (hx : Judges Γ x (.univ n)) :
    Judges Γ (rebuilding x) ((x.fn arrowType).fn ((Product x).fn (.univ 0))) := by
  have h := Judges.here (Γ:=Γ) (a:=x.fn arrowType)
  rw [wk_fn] at h
  rw [Expr.fn,wk_fn,wk_subst,sub_Product,← wk_subst]
  exact .lam (hx.fn (arrowTypeTyped Γ)) (rebuildTyped (hx.wk _) h)
theorem sameRebuild (hx : Judges Γ x (.univ n)) (hr : Judges Γ r (x.fn arrowType))
    (hr' : Judges Γ r' (x.fn arrowType)) (he : Judges Γ p (.two .ident r r')) :
    Judges Γ (rebuildPath x p) (.two .ident (rebuild x r) (rebuild x r')) := by
  have f := Judges.ap (rebuildingTyped hx) hr hr' he
  have ty := (productTyped hx).fn (Judges.typeU 0)
  exact f.conv (.ident ty (rebuildTyped hx hr) (rebuildTyped hx hr'))
    (.two (rebuildBeta x r) (rebuildBeta x r'))
end Diagram38

end RSTT.FlatParameters.Derivation
