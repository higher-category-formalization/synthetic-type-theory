import FlatParameters.Diagram38Target

/-! Extract the two names and the evidence of preservation under the
flat lock. Read the four tests from each name and glue the families. -/
namespace RSTT.FlatParameters.Derivation.Diagram38.Reverse
open TT LICS.Mode
open RelativeGluing (Product Glue productTyped glueTyped sub_Product sub_Glue)
open Categories (four names)
open GluingHorn.LocalCut (localUnary)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000
variable {Γ Δ : Env} {x q c a p z : Expr}

def glued (x q : Expr) :=
  let r := Expr.one .fst q
  Glue x (source x r) (dest x r) (arrow x r)

def named (x q : Expr) := names (Product x) (glued x q)
def tests (x q : Expr) := four (Product x) (glued x q)

theorem sub_glued (s : Sub) (x q : Expr) : sub s (glued x q) = glued (sub s x) (sub s q) := by
  simp only [glued,sub_Glue,sub_source,sub_dest,sub_arrow,sub]
theorem sub_named (s : Sub) (x q : Expr) : sub s (named x q) = named (sub s x) (sub s q) := by
  simp only [named,SmallNames.sub_names,sub_Product,sub_glued]
theorem sub_tests (s : Sub) (x q : Expr) : sub s (tests x q) = tests (sub s x) (sub s q) := by
  simp only [tests,SmallNames.sub_four,sub_Product,sub_glued]

theorem gluedTyped (hx : Judges Γ x (.univ 1)) (hq : Judges Γ q (target x)) :
    Judges Γ (glued x q) ((Product x).fn (.univ 0)) :=
  glueTyped hx (sourceTyped hx (recordOf hq)) (destTyped hx (recordOf hq))
    (arrowTyped hx (recordOf hq))

def inspect (x a p : Expr) :=
  Expr.one .out (.two .app (.one .fst (Categories.classify x a)) (.one .introFlat p))
theorem inspectTyped (hx : Judges (Γ.lock flat) x (.univ 1))
    (ha : Judges (Γ.lock flat) a (x.fn (.univ 0)))
    (hp : Judges (Γ.lock flat) p (names x a)) :
    Judges (Γ.lock flat) (inspect x a p) (four x a) :=
  .out ((Judges.fst (Categories.classifyTyped hx.again ha.again)).applyFn (.introFlat hp.again))

variable (hx : Judges (Γ.lock flat) x (.univ 1))
    (hq : Judges (Γ.lock flat) q (target x))
include hx hq

theorem testsAt (hc : Judges (Γ.lock flat) c (localUnary 0)) :
    ∃ t, Judges (Γ.lock flat) t (tests x q) := by
  have h := recordOf hq
  have a := sourceTyped hx h
  have b := destTyped hx h
  have d := dataOf hq
  have e := Categories.tailTyped d
  have l := inspectTyped hx a d.fst
  have r := inspectTyped hx b e.fst
  exact (MarkedRows.classified hc hx a b (arrowTyped hx h) l r (Categories.tailTyped e)).1

def label (x q t : Expr) :=
  Expr.one .out (SmallNames.classify 1 (Product x) (glued x q) (.one .introFlat t))

theorem labelTyped (ht : Judges (Γ.lock flat) p (tests x q)) :
    Judges (Γ.lock flat) (label x q p) (named x q) :=
  .out (SmallNames.classifyTyped (.inr rfl) (productTyped hx).again
    (gluedTyped hx hq).again (.introFlat ht.again))

theorem nameAt (hc : Judges (Γ.lock flat) c (localUnary 0)) :
    ∃ z, Judges (Γ.lock flat) z (named x q) := by
  obtain ⟨_,t⟩ := testsAt hx hq hc
  exact ⟨_,labelTyped hx hq t⟩

end RSTT.FlatParameters.Derivation.Diagram38.Reverse
