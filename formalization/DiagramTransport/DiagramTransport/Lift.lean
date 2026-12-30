import DiagramTransport.Cylinder

/-! Compute the actual action on every prism, before quotienting by homotopy. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.Simplicial.DiagramTransport
open SpaceBridge Transfer Transfer.Reedy DirectedUniverse
open Transfer.Double Families Split
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4500
open SpaceBridge.Transport
namespace Real
open CartesianMonoidalCategory
variable {B K : SSet.{u+1}} (a b : Hom (context B) Spaces.{u})

abbrev P := rowZero.obj (bundle a)
abbrev point := rowZero.map (map (Inverse.decode a).tag)

abbrev drop : P a ⟶ B := proj a ≫ rowZero.map (contextIso B).hom

theorem pb : IsPullback (point a) (drop a) family (row a) := by
  let e : rowZero.obj (obj (context B)) ≅ B := rowZero.mapIso (contextIso B)
  exact ((SpaceBridge.pull (Inverse.decode a)).map rowZero).of_iso (Iso.refl _) (Iso.refl _)
    e (Iso.refl _) (by simp) (by simp; rfl) (by simp) (by simp; rfl)

abbrev step : arrows a b ⟶ functions a b :=
  Sections.post (target a b) (rowZero.map (map Action.comparison))
    (q := rowZero.map (map funEnds)) rfl

theorem step_line (s : K ⟶ arrows a b) :
    decodeFun a b (s ≫ step a b) = Action.comparison.comp (line a b s) := by
  apply Transport.faithful
  rw [decodeFun_row,step,Sections.apply_post,← line_row]
  rfl

abbrev start (s : K ⟶ arrows a b) :=
  (Inverse.input (line a b s)).comp
    (arg a b (Action.comparison.comp (line a b s)) (line_ends a b s))

def datum (s : K ⟶ arrows a b) : Hom (context (P a ⊗ K)) Action.initialData :=
  (liftRow (rowZero.map (expressK (start a b s)))).choose

theorem datum_row (s : K ⟶ arrows a b) :
    row (datum a b s) = rowZero.map (expressK (start a b s)) :=
  (liftRow (rowZero.map (expressK (start a b s)))).choose_spec

def runPath (s : K ⟶ arrows a b) :=
  prism (Double.uncurry (Action.chosen.comp (datum a b s)))

theorem run_over (s : K ⟶ arrows a b) :
    runPath a b s ≫ family = ((drop a ▷ K) ▷ Δ[1]) ≫ path a b s := by
  refine (congrArg prism (congrArg Double.uncurry
    (congrArg (fun f => Hom.comp f (datum a b s)) Action.over))).trans ?_
  have e := congrArg (· ≫ rowZero.map (map (Sec.drop pointed Action.start))) (datum_row a b s)
  ext m z
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app e m) z.1
  exact congrArg (fun y : Action.arrows.level m.unop.len 0 =>
    (Double.uncurry (Hom.id Action.arrows)).app (y,Reedy.decode z.2))
    h

theorem run_zero (s : K ⟶ arrows a b) :
    SSet.ι₀ ≫ runPath a b s = CartesianMonoidalCategory.fst _ _ ≫ point a := by
  refine (congrArg row (congrArg (fun f => Hom.comp f (datum a b s)) Action.starts)).trans ?_
  refine (congrArg (· ≫ rowZero.map (map (Sec.var pointed Action.start).map)) (datum_row a b s)).trans ?_
  ext m z
  have e := congrArg Prod.fst (Hom.at (n := 0) (line_ends a b s) (z.1.val.1,z.2))
  exact Subtype.ext (Prod.ext e rfl)

theorem run_one (s : K ⟶ arrows a b) :
    SSet.ι₁ ≫ runPath a b s = Sections.run (s ≫ motion a b) := by
  have he : act a b (s ≫ step a b) =
      unpack a b (Action.comparison.comp (line a b s)) (line_ends a b s) := by
    unfold act
    simp only [step_line]
  have eq : Sections.run (s ≫ motion a b) =
      rowZero.map (unpack a b (Action.comparison.comp (line a b s)) (line_ends a b s)) := by
    rw [← he,← apply_restrict, Category.assoc]
    rfl
  let out := Covariant.atEnd pointObject 1 |>.comp Action.chosen
  change row (out.comp (datum a b s)) = _
  rw [eq]
  refine (congrArg (· ≫ rowZero.map (map out)) (datum_row a b s)).trans ?_
  ext m z
  let t := (arg a b (Action.comparison.comp (line a b s)) (line_ends a b s)).app
    (m := m.unop.len) (n := 0) z
  have h := Hom.at (congrArg Action.finish.comp Action.over) ((Inverse.input (line a b s)).app t)
  have k := Hom.at (Inverse.computes (line a b s)) t
  exact Subtype.ext (Prod.ext h k.symm)

end Real

end
end RSTT.Simplicial.DiagramTransport
