import FlatParameters.Glue36Classified
import FlatParameters.SmallNames

/-! Arrow codes and their three projected families in an open context. -/
namespace RSTT.FlatParameters.Derivation.Diagram38
open TT
open RelativeGluing (Product Map Glue sub_Map sub_Product sub_Glue productTyped)
open GlueLift (Preserves)
open Glue36
open Glue36.Applied (args)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

def tail (a : Expr) := Expr.bind .sigma (.univ 0) ((a.wk 0).fn (.var 0))
def arrowType := Expr.bind .sigma (.univ 0) (tail (.var 0))
def record (a b f : Expr) := Expr.pack arrowType a (.pack (tail a) b f)
def R (x a b f : Expr) := Expr.bind .lam x (record (Display.eval a) (Display.eval b) (Display.eval f))
def source (x r : Expr) := Expr.bind .lam x (.one .fst (Display.eval r))
def dest (x r : Expr) := Expr.bind .lam x (.one .fst (.one .snd (Display.eval r)))
def arrow (x r : Expr) := Expr.bind .lam x (.one .snd (.one .snd (Display.eval r)))
def decode (x a w : Expr) :=
  let s := args x a w
  R x (Applied.source s) (Applied.dest s) (Applied.alpha s)
def decoded (x d : Expr) :=
  Expr.two .app (FlatParameters.post (Product x) TT.cat TT.objects) d

theorem sub_tail (s : Sub) (a : Expr) : sub s (tail a) = tail (sub s a) := by
  simp only [tail,sub,sub_fn,sub_wk]; rfl
theorem sub_record (s : Sub) (a b f : Expr) :
    sub s (record a b f) = record (sub s a) (sub s b) (sub s f) := by
  simp only [record,sub,sub_tail]; rfl
theorem sub_R (s : Sub) (x a b f : Expr) :
    sub s (R x a b f) = R (sub s x) (sub s a) (sub s b) (sub s f) := by
  simp only [R,Display.eval,sub,sub_record,sub_wk]; rfl
theorem sub_source (s : Sub) (x r : Expr) :
    sub s (source x r) = source (sub s x) (sub s r) := by
  simp only [source,Display.eval,sub,sub_wk]; rfl
theorem sub_dest (s : Sub) (x r : Expr) :
    sub s (dest x r) = dest (sub s x) (sub s r) := by
  simp only [dest,Display.eval,sub,sub_wk]; rfl
theorem sub_arrow (s : Sub) (x r : Expr) :
    sub s (arrow x r) = arrow (sub s x) (sub s r) := by
  simp only [arrow,Display.eval,sub,sub_wk]; rfl
theorem sub_args (s : Sub) (x a w t : Expr) :
    sub s (sub (args x a w) t) = sub (args (sub s x) (sub s a) (sub s w)) t := by
  rw [sub_sub]
  apply congrArg (fun u => sub u t)
  funext i
  match i with
  | 0 | 1 | 2 | _+3 => rfl
theorem sub_decode (s : Sub) (x a w : Expr) :
    sub s (decode x a w) = decode (sub s x) (sub s a) (sub s w) := by
  simp only [decode,Applied.source,Applied.dest,Applied.alpha,sub_R,sub_args]
theorem sub_decoded (s : Sub) (x d : Expr) :
    sub s (decoded x d) = decoded (sub s x) (sub s d) := by
  simp only [decoded,sub,sub_post,sub_Product,
    constSub s (Categories.categoryTyped .empty),constSub s (Categories.objectsTyped .empty)]
end RSTT.FlatParameters.Derivation.Diagram38
