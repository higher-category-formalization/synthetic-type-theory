import TriangulatedModel.SpecSelection

/-!
# A single dependent sum for the tiny specification

First vary the candidate code Y with A and then its counit. Finally
test against an independent flat code D using a dependent product.
The dependent sum is the composite of the three displays. The
annotated variables are raw, so this composite is rowwise fibrant
and its interpretation as a type uses one injective replacement.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory

namespace Crisp.Spec.Package
open Generic

variable (n : ℕ)

abbrev params := candidates n D.{u} A
abbrev Ω := (params.{u} n).left ⨯ names.{u}
abbrev proj : Ω.{u} n ⟶ (params n).left := prod.fst
abbrev other : Ω.{u} n ⟶ names := prod.snd
abbrev argument := pull (other.{u} n) input

theorem arg_code : Universe.HasCode (argument.{u} n).hom := pull_code _ _ input_code

theorem A_code : Universe.HasCode A.{u}.hom := Generic.code first
theorem D_code : Universe.HasCode D.{u}.hom := Generic.code second

theorem obj_code : Universe.HasCode (obj n D.{u} A (proj n)).hom :=
  pull_code _ _ A_code

theorem rep_code : Universe.HasCode (rep n D.{u} A (proj n)).hom :=
  pull_code _ _ D_code

abbrev src := Universe.Split.maps (argument.{u} n) (rep n D A (proj n))
abbrev tgt := Crisp.tgt n (argument.{u} n) (obj n D A (proj n))

theorem src_code : Universe.HasCode (src.{u} n).hom :=
  maps_code _ _ (arg_code n) (rep_code n)

theorem tgt_code : Universe.HasCode (tgt.{u} n).hom :=
  maps_code _ _ (P_code n _ (arg_code n)) (obj_code n)

abbrev S := factor _ (src_code.{u} n)
abbrev T := factor _ (tgt_code.{u} n)

abbrev proofFamily := satisfies n D.{u} A (proj n) (argument n) (S n) (T n)

abbrev forget : (params.{u} n).left ⟶ names := (params n).hom ≫ first

abbrev sum : Fam names.{u} := Over.mk ((proofFamily n).hom ≫ constant.map (forget n))

theorem names_fib : IsFibrant names.{u} := by
  have := Universe.fibrant.{u}
  have := constantPoint.{u+1}.isRightAdjoint
  let p := terminal.from Universe.U.{u}
  exact (isFibrant_iff_of_isTerminal (point.map p)
    (terminalIsTerminal.isTerminalObj point.{u+1} _)).mpr (Rows.component p inferInstance (op star))

theorem extra (X : SSet.{u+1}) : Fibration (prod.fst : X ⨯ names.{u} ⟶ X) := by
  have := names_fib.{u}
  have t : IsPullback (prod.snd : X ⨯ names.{u} ⟶ names) prod.fst
      (terminal.from _) (terminal.from _) := by
    refine IsPullback.mk' (terminalIsTerminal.hom_ext _ _) ?_ ?_
    · exact fun _ _ _ e w => prod.hom_ext w e
    · exact fun _ a b _ => ⟨prod.lift b a,prod.lift_snd _ _,prod.lift_fst _ _⟩
  exact (fibration_iff _).mpr ((fibrations _).of_isPullback t (mem_fibrations _))

theorem forget_fib : Fibration (forget.{u} n) := by
  have := ((Universe.recognized _).mp A_code.{u}).2
  have := ((Universe.recognized _).mp D_code.{u}).2
  have := R_fib n A.{u}
  have c : Fibration (params.{u} n).hom :=
    Rows.component _ (maps_fib D ((R n).obj A)) (op star)
  have : Fibration first.{u} := extra _
  unfold forget
  infer_instance

theorem proof_fib : Fibration (proofFamily.{u} n).hom := by
  have : Fibration (proj.{u} n) := extra _
  exact satisfies_fib _ _ _ _ _ _ _

theorem rows : Universe.RowFib (sum.{u} n).hom := by
  intro Q
  have := Rows.component _ (proof_fib.{u} n) Q
  have := forget_fib.{u} n
  change Fibration (((proofFamily n).hom.app Q) ≫ forget.{u} n)
  infer_instance

theorem introduction : ∃ t : constant.obj names.{u} ⟶ (proofFamily n).left,
    t ≫ (proofFamily n).hom = constant.map (Selection.selectedPoint n) := by
  have := ((Universe.recognized _).mp A_code.{u}).2
  have := ((Universe.recognized _).mp D_code.{u}).2
  have := ((Universe.recognized _).mp (arg_code.{u} n)).2
  exact satisfies_good n D A (proj n) (argument n) (S n) (T n)
    (Selection.map n) (Selection.good n)

def tuple : constant.obj names.{u} ⟶ (sum n).left := (introduction n).choose

theorem tuple_projection :
    tuple.{u} n ≫ (proofFamily n).hom = constant.map (Selection.selectedPoint n) :=
  (introduction n).choose_spec

theorem tuple_code : tuple.{u} n ≫ (proofFamily n).hom ≫
    constant.map ((params n).hom ≫ second) = constant.map (point.map
      (X := constant.obj names.{u}) (Selection.code n)) := by
  rw [← Category.assoc,tuple_projection,← Functor.map_comp,← Category.assoc,
    Selection.point_over,Selection.pick,second,prod.lift_snd]

theorem tuple_counit : tuple.{u} n ≫ (proofFamily n).hom ≫
    constant.map (counits n D A).hom.left =
    constant.map ((parameters ((P n).obj D)).homEquiv _ _
      (action n D A (Selection.map n))).left := by
  rw [← Category.assoc,tuple_projection,← Functor.map_comp]
  exact congrArg (fun f => constant.map (Over.Hom.left f))
    (choose_counit n D A (Selection.map n))

theorem tuple_over : tuple.{u} n ≫ (sum n).hom = 𝟙 _ := by
  change _ ≫ (proofFamily n).hom ≫ constant.map (forget n) = _
  rw [← Category.assoc,tuple_projection,← Functor.map_comp,forget,Selection.point_first]
  exact constant.map_id _

abbrev model := Universe.Split.replace (sum.{u} n)

def sectionMap := tuple.{u} n ≫ (model n).i.left

theorem section_over : sectionMap.{u} n ≫ (model n).q.hom = 𝟙 _ := by
  rw [sectionMap,Category.assoc,Over.w,tuple_over]

theorem stable {Γ : Cubes.{u+1}} (x : Γ ⟶ constant.obj names.{u}) :
    trivialCofibrations _ ((Universe.Split.act (model n).i).app (Over.mk x)).left :=
  Universe.Split.trivial _ _ (rows n) (Universe.Split.row_q _)

end Crisp.Spec.Package
end RSTT.Triangulated
