import RepresentableYoneda.Compose

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty Opposite
open HigherToposTheory HigherToposTheory.BisimplicialReedy
open LeanFormalizations.CompleteSegalSpaces
open ReedySliceRestriction YonedaArrowComparison
open scoped Simplicial SSet.modelCategoryQuillen

namespace RSTT.Simplicial.Split.Representable
open VerticalSlice
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 330000
set_option maxRecDepth 4096

variable {A B E X : BisimplicialSet.{u}} {K L : SSet.{u}}
open LeanFormalizations.Quasicategories
variable (a b c : Vertex X)

open CartesianMonoidalCategory
variable {p : E ⟶ X} {q : B ⟶ X}

/-- Apply a parameterized map over X to a parameterized point. -/
def act (f : K ⟶ Space p q) (x : K ⟶ atFiber a p) : K ⟶ atFiber a q :=
  let u := (verticalParameterHomEquiv K E).symm (x ≫ proj a p)
  pullback.lift
    (verticalParameterHomEquiv K B (CartesianMonoidalCategory.lift u (𝟙 _) ≫ family q p f))
    (x ≫ pullback.snd _ _) (by
      rw [← in_base, Category.assoc, family_comp, lift_fst_assoc, in_base]
      unfold u proj
      rw [Equiv.apply_symm_apply,Category.assoc,Category.assoc, pullback.condition])

/-- §9.2 in families, strictly on forward evaluations. -/
theorem natural (f : K ⟶ Space p q) (s : K ⟶ Space (rep a) p) :
    seq s f ≫ covariantYonedaEvaluation q a = act a f (s ≫ covariantYonedaEvaluation p a) := by
  apply pullback.hom_ext _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc,read,seq_family,act,pullback.lift_fst,Category.assoc,read,
    Equiv.symm_apply_apply,← Category.assoc]
  apply congrArg (verticalParameterHomEquiv K B)
  apply congrArg (· ≫ family q p f)
  apply CartesianMonoidalCategory.hom_ext <;> simp [constantPair]

variable (hx : IsCompleteSegalSpaceSpec X)
include hx

theorem normalized (a b : Vertex X) : ∃ i : edges a b ⟶ maps a b,
    i ≫ evaluation a b = 𝟙 _ ∧
    (∀ e : b = a, ident a ≫ (e ▸ i : edges a a ⟶ maps a a) = unitMap (rep a) Δ[0]) := by
  by_cases h : b = a
  · subst b
    let : Mono (ident a) := ⟨fun g h _ => SSet.stdSimplex.isTerminalObj₀.hom_ext g h⟩
    obtain ⟨i,j,k⟩ := RelativeYoneda.sectionAt (trivial a a hx) (ident a) (unitMap (rep a) Δ[0]) rfl
    exact ⟨i,k,fun _ => j⟩
  · obtain ⟨i,k⟩ := RelativeYoneda.sectionOf (trivial a b hx)
    exact ⟨i,k,fun e => (h e).elim⟩

def inverse := (normalized hx a b).choose

theorem right : inverse a b hx ≫ evaluation a b = 𝟙 _ :=
  (normalized hx a b).choose_spec.1

theorem leftUnit : ident a ≫ inverse a a hx = unitMap (rep a) Δ[0] :=
  (normalized hx a a).choose_spec.2 rfl

/-- An explicit coherent homotopy over the displayed evaluation. -/
def OverPath {S T : SSet.{u}} (q : S ⟶ T) (f g : K ⟶ S) : Prop :=
  ∃ H : K ⊗ SSet.coherentIso ⟶ S,
    CartesianMonoidalCategory.lift (𝟙 K) (SSet.const SSet.coherentIso.x₀) ≫ H = f ∧
    CartesianMonoidalCategory.lift (𝟙 K) (SSet.const SSet.coherentIso.x₁) ≫ H = g ∧
    H ≫ q = fst _ _ ≫ f ≫ q

theorem inverseSquare (hq : IsReedyLeftFibration q)
    (i : atFiber a p ⟶ Space (rep a) p) (j : atFiber a q ⟶ Space (rep a) q)
    (hi : i ≫ covariantYonedaEvaluation p a = 𝟙 _)
    (hj : j ≫ covariantYonedaEvaluation q a = 𝟙 _)
    (f : K ⟶ Space p q) (x : K ⟶ atFiber a p) :
    OverPath (covariantYonedaEvaluation q a) (seq (x ≫ i) f) (act a f x ≫ j) := by
  apply RelativeYoneda.choicePath (RelativeYoneda.join a hx hq)
  rw [natural, Category.assoc,hi,Category.comp_id,Category.assoc,hj,Category.comp_id]

variable {a b c}

def compose (f : K ⟶ edges a b) (g : K ⟶ edges b c) : K ⟶ edges a c :=
  seq (f ≫ inverse a b hx) (g ≫ inverse b c hx) ≫ evaluation a c

theorem precomposition (f : K ⟶ edges a b) (g : K ⟶ edges b c) :
    OverPath (evaluation a c)
      (seq (f ≫ inverse a b hx) (g ≫ inverse b c hx))
      (compose hx f g ≫ inverse a c hx) := by
  apply RelativeYoneda.choicePath (trivial a c hx)
  rw [Category.assoc,right,Category.comp_id]
  rfl

end
end RSTT.Simplicial.Split.Representable
