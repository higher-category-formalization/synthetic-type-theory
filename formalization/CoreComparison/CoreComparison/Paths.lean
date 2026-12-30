import CoreComparison.Lift

/-! The vertical interval is an independent parameter. A map out of a
Reedy fibrant source with a prescribed row has unique components up to
vertical simplicial homotopy. -/
open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite
open LeanFormalizations.Quasicategories LeanFormalizations.CompleteSegalSpaces
open HigherToposTheory
open RSTT.RezkComparison.GroupoidAxes RSTT.YonedaBridge
open scoped Simplicial LeanFormalizations.CompleteSegalSpaces

namespace RSTT.FlatComparison
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
variable {X Y Z : BisimplicialSet.{u}}

open CartesianMonoidalCategory (fst)

abbrev Two : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} (Fin 2))
def ends : Two.{u} ⟶ Δ[1] where
  app d := TypeCat.ofHom fun x => SSet.stdSimplex.const 1 x.down d
  naturality _ _ _ := rfl

instance : Mono ends.{u} := by
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro d
  apply (mono_iff_injective _).mpr
  intro x y e
  exact ULift.ext (congrArg (fun z : (Δ[1] : SSet.{u}).obj d => SSet.stdSimplex.asOrderHom z 0) e)

abbrev c := (Functor.const SimplexCategoryᵒᵖ : SSet.{u} ⥤ BisimplicialSet.{u})

def both (f g : X ⟶ Y) : X ⊗ c.obj Two ⟶ Y where
  app d := {
    app := fun e => TypeCat.ofHom fun x =>
      if x.2.down = 0 then (f.app d).app e x.1 else (g.app d).app e x.1
    naturality := by
      intro i j k
      apply ConcreteCategory.hom_ext
      rintro ⟨x,⟨r⟩⟩
      fin_cases r
      · exact ConcreteCategory.congr_hom ((f.app d).naturality k) x
      · exact ConcreteCategory.congr_hom ((g.app d).naturality k) x }
  naturality := by
    intro i j k
    apply NatTrans.ext; funext e
    apply ConcreteCategory.hom_ext
    rintro ⟨x,⟨r⟩⟩
    fin_cases r
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality k) e) x
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (g.naturality k) e) x

def columnSquare {i : Z ⟶ X}
    (s : (curriedTensor BisimplicialSet.{u}).PushoutObjObj i (c.map ends)) (n : ℕ) :
    (curriedTensor SSet).PushoutObjObj ((horizontalColumnFunctor n).map i)
      ((horizontalColumnFunctor n).map (c.map ends)) where
  pt := (horizontalColumnFunctor n).obj s.pt
  inl := (horizontalColumnFunctor n).map s.inl
  inr := (horizontalColumnFunctor n).map s.inr
  isPushout := (horizontalColumnFunctor.{u} n).map_isPushout s.isPushout
  ι := (horizontalColumnFunctor n).map s.ι
  inl_ι := ((horizontalColumnFunctor n).map_comp s.inl s.ι).symm.trans
    (congrArg (horizontalColumnFunctor n).map s.inl_ι)
  inr_ι := ((horizontalColumnFunctor n).map_comp s.inr s.ι).symm.trans
    (congrArg (horizontalColumnFunctor n).map s.inr_ι)

theorem vertical {i : Z ⟶ X} (hi : ∀ n,
    SSet.categoricalAnodyneExtensions ((horizontalColumnFunctor n).map i))
    (hy : IsCompleteSegalSpaceSpec Y) {f g : X ⟶ Y} (e : i ≫ f = i ≫ g) :
    ∀ d, Nonempty (SSet.Homotopy (f.app d) (g.app d)) := by
  let s := Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet.{u}) i (c.map ends)
  have ha (n : ℕ) : SSet.categoricalAnodyneExtensions ((horizontalColumnFunctor n).map s.ι) := by
    have : Mono ((horizontalColumnFunctor n).map i) := (hi n).1
    have : Mono ((horizontalColumnFunctor n).map (c.map ends.{u})) := by
      apply (NatTrans.mono_iff_mono_app _).mpr
      intro d
      apply (mono_iff_injective _).mpr
      intro x y eq
      exact ULift.ext (congrArg (fun z : (Δ[1] : SSet.{u}).obj (op ⦋n⦌) =>
        SSet.stdSimplex.asOrderHom z 0) eq)
    exact SSet.categoricalAnodyneExtensions_pushoutObjObjι (columnSquare s n) (.inl (hi n).2)
  let k := fst Z (c.obj (Δ[1] : SSet.{u})) ≫ i ≫ f
  have w : (i ▷ c.obj Two) ≫ both f g = (Z ◁ c.map ends) ≫ k := by
    apply NatTrans.ext; funext d; apply NatTrans.ext; funext t
    apply ConcreteCategory.hom_ext
    rintro ⟨x,⟨r⟩⟩
    fin_cases r
    · rfl
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e.symm d) t) x
  obtain ⟨b,hb,_⟩ := s.isPushout.exists_desc (both f g) k w
  obtain ⟨l,hl⟩ := extend ha hy b
  have a : (X ◁ c.map ends) ≫ l = both f g := by
    exact (congrArg (· ≫ l) s.inl_ι.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (s.inl ≫ ·) hl).trans hb))
  intro d
  refine ⟨⟨l.app d,?_,?_,?_⟩⟩
  · apply NatTrans.ext; funext t; apply ConcreteCategory.hom_ext; intro x
    have he := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app a d) t)
      (show ((X ⊗ c.obj Two).obj d).obj t from (x, ULift.up (0 : Fin 2)))
    exact he
  · apply NatTrans.ext; funext t; apply ConcreteCategory.hom_ext; intro x
    have he := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app a d) t)
      (show ((X ⊗ c.obj Two).obj d).obj t from (x, ULift.up (1 : Fin 2)))
    exact he
  · ext t x; exact x.1.property.elim

end
end RSTT.FlatComparison
