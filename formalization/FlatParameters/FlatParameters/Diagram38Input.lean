import FlatParameters.Diagram38Target

/-! The original classifier name, the pulled tests, and the vertical choice on the cylinder. -/
namespace RSTT.FlatParameters.Derivation.Diagram38
open TT
open RelativeGluing (Product Map Glue sub_Map sub_Product sub_Glue productTyped)
open GlueLift (Preserves)
open Glue36
open Glue36.Applied (args)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

def input (x : Expr) := (Product x).fn TT.cat
def name (x d : Expr) :=
  let a := decoded x d
  Expr.pack (Categories.names (Product x) a) d (.one .refl a)
def tests (x d : Expr) := SmallNames.send (Product x) d TT.objects Categories.decodeConditions
def witness (x d : Expr) := Cocart.restrict 1 (Product x) d (Applied.choices Categories.decodeConditions)
def output (x d : Expr) := decode x (decoded x d) (witness x d)

theorem sub_input (s : Sub) (x : Expr) : sub s (input x) = input (sub s x) := by
  rw [input,sub_fn,sub_Product,constSub _ (Categories.categoryTyped .empty)]; rfl
theorem sub_witness (s : Sub) (x d : Expr) :
    sub s (witness x d) = witness (sub s x) (sub s d) := by
  simp only [witness,Cocart.restrict,sub_after,Transpose.sub_act,Transpose.sub_cubes,
    sub_Product,constSub _ (Applied.choicesTyped (Categories.decoder .empty))]
theorem sub_output (s : Sub) (x d : Expr) :
    sub s (output x d) = output (sub s x) (sub s d) := by
  rw [output,sub_decode,sub_decoded,sub_witness]; rfl

theorem choicesBeta (x d : Expr) : Conv (Applied.choices (tests x d)) (witness x d) :=
  .trans (.one (.one .snd)) (.trans (.one .snd) .snd)
theorem fourCongr (x : Expr) {a b : Expr} (h : Conv a b) :
    Conv (Categories.four x a) (Categories.four x b) := by
  have e := convFeed (.refl x) h (Categories.four (.var 1) (.var 0))
  simp only [SmallNames.sub_four,sub,feed1,feed0] at e
  exact e
theorem coherentCongr (x : Expr) {a b : Expr} (h : Conv a b) :
    Conv (Categories.coherent x a) (Categories.coherent x b) := by
  have e := convFeed (.refl x) h (Categories.coherent (.var 1) (.var 0))
  simp only [Applied.subCoherent,sub,feed1,feed0] at e
  exact e

variable {Γ : Env} {x d : Expr}
theorem inputTyped (hx : Judges Γ x (.univ 1)) : Judges Γ (input x) (.univ 1) :=
  (productTyped hx).fn (Categories.categoryTyped Γ)
variable (hx : Judges Γ x (.univ 1)) (hd : Judges Γ d (input x))
include hx hd
theorem decodedTyped : Judges Γ (decoded x d) ((Product x).fn (.univ 0)) :=
  ((productTyped hx).post (Categories.categoryTyped Γ) (Categories.objectsTyped Γ)).applyFn hd
theorem nameTyped : Judges Γ (name x d) (Categories.names (Product x) (decoded x d)) :=
  pairFiber (inputTyped hx) ((productTyped hx).fn (.typeU 0))
    ((productTyped hx).post (Categories.categoryTyped Γ) (Categories.objectsTyped Γ))
    (decodedTyped hx hd) hd (.refl (decodedTyped hx hd))
theorem testsTyped : Judges Γ (tests x d) (Categories.four (Product x) (decoded x d)) :=
  (SmallNames.sendTyped (Categories.categoryTyped Γ) (productTyped hx) hd
    (Categories.objectsTyped Γ) (Categories.decoder Γ)).conv
      (SmallNames.fourTyped (productTyped hx) (decodedTyped hx hd))
      (fourCongr _ (.symm (postBeta _ _ _ _)))
theorem witnessTyped : Judges Γ (witness x d) (Categories.coherent (Product x) (decoded x d)) :=
  (Cocart.restrictTyped 1 (productTyped hx) (Categories.categoryTyped Γ) hd
    (Categories.objectsTyped Γ) (Categories.liftsTyped Γ) (Categories.decoderCoherent Γ)).conv
    (Transpose.testedTyped 1 (productTyped hx) (Categories.liftsTyped Γ) (decodedTyped hx hd))
    (coherentCongr _ (.symm (postBeta _ _ _ _)))
theorem outputTyped : Judges Γ (output x d) (x.fn arrowType) :=
  decodeTyped hx (decodedTyped hx hd) (witnessTyped hx hd)
end RSTT.FlatParameters.Derivation.Diagram38
