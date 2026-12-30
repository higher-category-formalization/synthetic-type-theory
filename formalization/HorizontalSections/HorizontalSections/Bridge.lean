import HorizontalSections.Constant

/-! Compare the two simplicial objects of sections. The isomorphism is
natural for restriction along any map of indexing simplicial sets. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.HorizontalSections
open YonedaBridge
open ReedySliceRestriction
open CartesianMonoidalCategory MonoidalClosed
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4500
variable {D T E B : SSet.{u}} {n m : ℕ}

abbrev test (p : E ⟶ B) (r : V.obj D ⟶ N.obj B) := verticalSliceMappingSpace (N.map p) r
abbrev target (p : E ⟶ B) (r : V.obj D ⟶ N.obj B) := sectionSpace p (row r)

def probe (p : E ⟶ B) (r : V.obj D ⟶ N.obj B) (n : ℕ) :
    (Δ[n] ⟶ test p r) ≃ (I n ⟶ target p r) :=
  (verticalSliceMappingSpaceHomEquiv _ _ _).trans
    ((Equiv.subtypeEquiv (realization n D E) (by
      intro a
      rw [← (realization n D B).apply_eq_iff_eq,post,constant])).trans
        (sectionSpaceHomEquiv p (row r) (I n)).symm)

theorem probe_apply (p : E ⟶ B) (r : V.obj D ⟶ N.obj B) (s : Δ[n] ⟶ test p r) :
    (sectionSpaceHomEquiv p (row r) (I n) (probe p r n s)).val =
      realization n D E (family _ _ s) := by
  unfold probe
  rw [Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem probe_nat (p : E ⟶ B) (r : V.obj D ⟶ N.obj B) (s : Δ[n] ⟶ test p r)
    (i : ⦋m⦌ ⟶ ⦋n⦌) :
    probe p r m (SSet.stdSimplex.map i ≫ s) = ordinalGroupoidNerve.map i ≫ probe p r n s := by
  apply (sectionSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  rw [probe_apply,family_precomp,vertical,← probe_apply]
  change _ = uncurry ((_ ≫ _) ≫ _)
  rw [Category.assoc,uncurry_natural_left]
  rfl

def unit (K : SSet.{u}) : Δ[0] ⊗ K ≅ K :=
  ⟨snd _ _,lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _),
    by
      apply CartesianMonoidalCategory.hom_ext
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    , by simp⟩

def weight (S : SSet.{u}) (n : ℕ) : Axes.objects (N.obj S) _⦋n⦌ ≃ (I n ⟶ S) :=
  (coherentNerveSimplexEquiv S ⦋0⦌ ⦋n⦌).trans (Iso.homCongr (unit (I n)) (Iso.refl _))

theorem weight_apply (S : SSet.{u}) (x : Axes.objects (N.obj S) _⦋n⦌) :
    weight S n x = (unit _).inv ≫ coherentNerveSimplexEquiv S ⦋0⦌ ⦋n⦌ x := rfl

theorem weight_nat (S : SSet.{u}) (x : Axes.objects (N.obj S) _⦋n⦌) (i : ⦋m⦌ ⟶ ⦋n⦌) :
    weight S m ((Axes.objects (N.obj S)).map i.op x) =
      ordinalGroupoidNerve.map i ≫ weight S n x := by
  rw [weight_apply,weight_apply,coherentNerveSimplexEquiv_vertical,← Category.assoc,← Category.assoc]
  apply congrArg (· ≫ _)
  apply CartesianMonoidalCategory.hom_ext
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · simp [unit]

theorem weight_map {S T : SSet.{u}} (f : S ⟶ T) (x : Axes.objects (N.obj S) _⦋n⦌) :
    weight T n (((N.map f).app (op ⦋0⦌)).app _ x) = weight S n x ≫ f := by
  rw [weight_apply,weight_apply,coherentNerveSimplexEquiv_map,Category.assoc]

def piece (p : E ⟶ B) (r : V.obj D ⟶ N.obj B) (n : ℕ) :
    test p r _⦋n⦌ ≃ Axes.objects (N.obj (target p r)) _⦋n⦌ :=
  SSet.yonedaEquiv.symm.trans ((probe p r n).trans (weight _ n).symm)

theorem piece_apply (p : E ⟶ B) (r : V.obj D ⟶ N.obj B) (x : test p r _⦋n⦌) :
    weight _ n (piece p r n x) = probe p r n (SSet.yonedaEquiv.symm x) :=
  (weight _ n).apply_symm_apply _

def compare (p : E ⟶ B) (r : V.obj D ⟶ N.obj B) :
    test p r ≅ Axes.objects (N.obj (target p r)) :=
  NatIso.ofComponents (fun n => (piece p r n.unop.len).toIso) (by
    intro n m f
    apply ConcreteCategory.hom_ext
    intro x
    change piece p r _ ((test p r).map f x) =
      (Axes.objects (N.obj (target p r))).map f (piece p r _ x)
    apply (weight _ _).injective
    refine Eq.trans ?_ (weight_nat _ (piece p r _ x) f.unop).symm
    rw [piece_apply,piece_apply,← probe_nat]
    apply congrArg (probe _ _ _)
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply,← SSet.yonedaEquiv_naturality,Equiv.apply_symm_apply]
    rfl)

theorem restriction_run {A B Y K : SSet.{u}} (p : E ⟶ B) (r : A ⟶ B) (i : Y ⟶ A)
    (s : K ⟶ sectionSpace p r) :
    (sectionSpaceHomEquiv p (i ≫ r) _ (s ≫ sectionSpaceRestriction i p r)).val =
      i ▷ K ≫ (sectionSpaceHomEquiv p r _ s).val := by
  change uncurry ((_ ≫ _) ≫ pullback.fst _ _) = _ ≫ uncurry (s ≫ _)
  rw [Category.assoc,sectionSpaceRestriction,pullback.lift_fst,← Category.assoc,uncurry_pre_app]

theorem restrict (p : E ⟶ B) (r : V.obj D ⟶ N.obj B) (i : T ⟶ D) :
    restriction (V.map i) (N.map p) r ≫ (compare p (V.map i ≫ r)).hom =
      (compare p r).hom ≫ (N.map (sectionSpaceRestriction i p (row r))).app (op ⦋0⦌) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  change piece p (V.map i ≫ r) _ ((restriction _ _ r).app _ x) =
    ((N.map (sectionSpaceRestriction i p (row r))).app _).app _ (piece p r _ x)
  apply (weight (target p (V.map i ≫ r)) _).injective
  refine Eq.trans ?_ (weight_map (sectionSpaceRestriction i p (row r)) _).symm
  rw [piece_apply,piece_apply,← SSet.yonedaEquiv_symm_comp]
  apply (sectionSpaceHomEquiv p (i ≫ row r) _).injective
  apply Subtype.ext
  rw [restriction_run,probe_apply]
  exact (probe_apply p (V.map i ≫ r) _).trans (by rw [family_restriction,pre])

end
end RSTT.HorizontalSections
