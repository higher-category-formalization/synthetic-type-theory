import FlatParameters.Diagram38Names

/-! The comparison accepts the actual name, family tests and chosen lifts as open arguments. -/
namespace RSTT.FlatParameters.Derivation.Diagram38
open TT
open RelativeGluing (Product Map Glue sub_Map sub_Product sub_Glue productTyped)
open GlueLift (Preserves)
open Glue36
open Glue36.Applied (args)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

def evidence (x a u w n : Expr) :=
  let s := args x a w
  MarkedNames.pack x (Applied.source s) (Applied.dest s) (Applied.alpha s)
    (axisName s n false) (axisName s n true) (keep x a u w)
def fromFamily (x a u w n : Expr) := package x (decode x a w) (evidence x a u w n)

variable {Γ : Env} {x a u w n d : Expr}
theorem evidenceTyped
    (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a ((Product x).fn (.univ 0)))
    (hu : Judges Γ u (Categories.four (Product x) a))
    (hw : Judges Γ w (Categories.coherent (Product x) a))
    (hn : Judges Γ n (Categories.names (Product x) a)) :
    Judges Γ (evidence x a u w n) (data x (decode x a w)) := by
  have s : SubOK (Open.context .empty 1) Γ (args x a w) := Applied.assigned hx ha hw
  have t := MarkedNames.packTyped (by decide) hx (Applied.atAxisTyped s false)
    (Applied.atAxisTyped s true) (Applied.alphaTyped s)
    (cutTyped s hn false) (cutTyped s hn true) (keepTyped hx ha hu hw)
  exact t.conv (dataTyped hx (decodeTyped hx ha hw)) (.symm
    (dataCongr x (sourceBeta x a w) (destBeta x a w) (arrowBeta x a w)))

theorem fromFamilyTyped
    (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a ((Product x).fn (.univ 0)))
    (hu : Judges Γ u (Categories.four (Product x) a))
    (hw : Judges Γ w (Categories.coherent (Product x) a))
    (hn : Judges Γ n (Categories.names (Product x) a)) :
    Judges Γ (fromFamily x a u w n) (target x) :=
  packTyped hx (decodeTyped hx ha hw) (evidenceTyped hx ha hu hw hn)

def proof (x d : Expr) := evidence x (decoded x d) (tests x d) (witness x d) (name x d)
def read (x d : Expr) := package x (output x d) (proof x d)
theorem proofTyped (hx : Judges Γ x (.univ 1)) (hd : Judges Γ d (input x)) :
    Judges Γ (proof x d) (data x (output x d)) :=
  evidenceTyped hx (decodedTyped hx hd) (testsTyped hx hd) (witnessTyped hx hd) (nameTyped hx hd)
theorem readTyped (hx : Judges Γ x (.univ 1)) (hd : Judges Γ d (input x)) :
    Judges Γ (read x d) (target x) :=
  fromFamilyTyped hx (decodedTyped hx hd) (testsTyped hx hd) (witnessTyped hx hd) (nameTyped hx hd)
theorem readBeta (x d : Expr) : Conv (.one .fst (read x d)) (output x d) := .fst
end RSTT.FlatParameters.Derivation.Diagram38
