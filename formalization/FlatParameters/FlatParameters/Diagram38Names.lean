import FlatParameters.Diagram38Input

/-! Open endpoint names by restricting the original name and retaining its path. -/
namespace RSTT.FlatParameters.Derivation.Diagram38
open TT
open RelativeGluing (Product Map Glue sub_Map sub_Product sub_Glue productTyped)
open GlueLift (Preserves)
open Glue36
open Glue36.Applied (args)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000


theorem namesCongr (x : Expr) {a b : Expr} (h : Conv a b) :
    Conv (Categories.names x a) (Categories.names x b) := by
  have e := convFeed (.refl x) h (Categories.names (.var 1) (.var 0))
  simp only [SmallNames.sub_names,sub,feed1,feed0] at e
  exact e

theorem dataCongr (x : Expr) {a b f a' b' f' : Expr} (ha : Conv a a') (hb : Conv b b')
    (hf : Conv f f') : Conv (MarkedNames.data x a b f) (MarkedNames.data x a' b' f') := by
  have t := convSub (s:=MarkedRows.fourArgs x a b f) (t:=MarkedRows.fourArgs x a' b' f')
    (by intro i; match i with
        | 0 => exact hf
        | 1 => exact hb
        | 2 => exact ha
        | 3 | _+4 => exact .refl _) (MarkedNames.data (.var 3) (.var 2) (.var 1) (.var 0))
  rw [MarkedNames.sub_data,MarkedNames.sub_data] at t
  exact t

def axisName (s : Sub) (n : Expr) (j : Bool) :=
  SmallNames.cut (Product (Applied.X s)) (Applied.X s) (sub s (Applied.inclusion j))
    (Applied.A s) n

theorem cutTyped {Γ : Env} {s : Sub} {n : Expr}
    (hs : SubOK (Open.context .empty 1) Γ s)
    (hn : Judges Γ n (Categories.names (Product (Applied.X s)) (Applied.A s))) (j : Bool) :
    Judges Γ (axisName s n j) (Categories.names (Applied.X s) (Applied.atAxis s j)) := by
  have x := Applied.baseTyped hs
  have p := (Applied.embedTyped j).replace hs
  rw [sub_fn,sub_Product] at p
  have c := (Applied.comparison j).subst s
  rw [sub_after] at c
  exact (SmallNames.cutTyped (productTyped x) x p (Applied.familyTyped hs) hn).conv
    (Categories.namesTyped x (Applied.atAxisTyped hs j)) (namesCongr _ c.symm)

def keep (x a u w : Expr) :=
  let r := Expr.one .fst (.one .snd u)
  let v := Triangle.promote (Product x) a (.one .fst (.one .snd (.one .snd u)))
  sub (Applied.stage x a r v w) (Transport35.picked 1)
theorem keepTyped {Γ : Env} {x a u w : Expr}
    (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a ((Product x).fn (.univ 0)))
    (hu : Judges Γ u (Categories.four (Product x) a))
    (hw : Judges Γ w (Categories.coherent (Product x) a)) :
    let s := args x a w
    Judges Γ (keep x a u w) (Preserves x (Applied.source s) (Applied.dest s) (Applied.alpha s)) := by
  have k : Judges (Transport35.Product.stage .empty 1) (Transport35.picked 1)
      (Preserves (.var 4) (Applied.source Applied.restrict) (Applied.dest Applied.restrict)
        (Applied.alpha Applied.restrict)) := Transport35.onChosen .empty 1 (.inr rfl)
  have v := Categories.tailTyped hu
  have r := Triangle.promoteTyped (productTyped hx) ha (Categories.tailTyped v).fst
  have t := k.replace (Applied.assignStage hx ha v.fst r hw)
  rw [Applied.subPreserves,Applied.source,Applied.dest,Applied.alpha,
    Applied.compose,Applied.compose,Applied.compose] at t
  exact t
end RSTT.FlatParameters.Derivation.Diagram38
