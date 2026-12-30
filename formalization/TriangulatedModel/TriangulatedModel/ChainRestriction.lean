import TriangulatedModel.ChainMatching

/-!
# Restriction to the chains preserves fibrations

Test relative matching maps. A vertical lifting problem against
a trivial cofibration gives a cubical lifting problem against the
pushout product with the sieve of non-surjective maps.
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


open LeanFormalizations.CompleteSegalSpaces
open MonoidalCategory

namespace Chain
attribute [local semireducible] SimplexCategory.Hom

variable {X Y : Cubes.{u}} {K L : SSet.{u}} {n : ℕ} (p : X ⟶ Y)

abbrev row (X : Cubes.{u}) (n : ℕ) := X.obj (op (simplex n))
abbrev matchMap (X : Cubes.{u}) (n : ℕ) := matchingMap (restrict.obj X) n
abbrev realize {X : Cubes.{u}} (n : ℕ) (f : K ⟶ row X n) := Represent.realize (simplex n) f

theorem match_restrict (f : K ⟶ row X n) :
    evaluate (f ≫ matchMap X n) = inclusion n ▷ constant.obj K ≫ realize n f := by
  ext P d z
  let g := z.1.down
  let y := image g
  have eq : leg y ≫ Shape.incl.map y.faceHom = (show P.unop ⟶ simplex n from g.val) := by
    apply OrderHom.ext
    exact funext y.eq
  have s : X.map (Shape.incl.map y.faceHom).op ≫ X.map (leg y).op = X.map
      (show P.unop ⟶ simplex n from g.val).op := by
    rw [← X.map_comp,← op_comp,eq]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app s d) (f.app d z.2)

theorem realize_post (f : K ⟶ row X n) :
    realize n (f ≫ p.app (op (simplex n))) = realize n f ≫ p := by
  ext P d z
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (p.naturality z.1.down.op) d)
    (f.app d z.2)).symm

theorem realize_inj {f g : K ⟶ row X n} (h : realize n f = realize n g) : f = g :=
  ((Represent.adjunction (simplex n)).homEquiv K X).symm.injective h

theorem lift [Fibration p] (i : K ⟶ L) (hi : trivialCofibrations _ i)
    (a : K ⟶ row X n) (b : L ⟶ Match X n) (c : L ⟶ row Y n)
    (l : a ≫ matchMap X n = i ≫ b) (r : a ≫ p.app (op (simplex n)) = i ≫ c)
    (w : b ≫ horizontalWeightedLimitMap (restrict.map p) ∂Δ[n] = c ≫ matchMap Y n) :
    ∃ d : L ⟶ row X n, i ≫ d = a ∧ d ≫ matchMap X n = b ∧
      d ≫ p.app (op (simplex n)) = c := by
  let Q := Functor.PushoutObjObj.ofHasPushout (curriedTensor Cubes.{u})
    (inclusion n) (constant.map i)
  have hc := constant_quillen.map_trivialCofibration i hi
  obtain ⟨cm,cw⟩ := (mem_trivialCofibrations_iff _).mp hc
  have t := pushout_trivial (inferInstanceAs (Mono (inclusion.{u} n))) ((cof_iff _).mp cm) (.inr cw) Q
  have := MorphismProperty.hasLiftingProperty_of_wfs _ _ t (mem_fibrations p)
  have e : inclusion n ▷ constant.obj K ≫ realize n a =
      sieve n ◁ constant.map i ≫ evaluate b := by rw [← match_restrict,l,pre]
  let u := Q.isPushout.desc _ _ e
  have sq : CommSq u Q.ι p (realize n c) := by
    constructor
    apply Q.isPushout.hom_ext
    · rw [← Category.assoc,← Category.assoc _ Q.ι, Q.inl_ι]
      unfold u
      rw [Q.isPushout.inl_desc,← realize_post,r]
      rfl
    · rw [← Category.assoc,← Category.assoc _ Q.ι,Q.inr_ι]
      unfold u
      rw [Q.isPushout.inr_desc,← post,w,match_restrict]
      rfl
  let d := (Represent.adjunction (simplex n)).homEquiv L X sq.lift
  have d' : realize n d = sq.lift := ((Represent.adjunction (simplex n)).homEquiv L X).symm_apply_apply sq.lift
  refine ⟨d,realize_inj ?_,injective ?_,realize_inj ?_⟩
  · change (represent (simplex n) ◁ constant.map i) ≫ realize n d = _
    rw [d']
    exact (congrArg (· ≫ sq.lift) Q.inl_ι.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (Q.inl ≫ ·) sq.fac_left).trans (Q.isPushout.inl_desc _ _ e)))
  · rw [match_restrict,d']
    exact (congrArg (· ≫ sq.lift) Q.inr_ι.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (Q.inr ≫ ·) sq.fac_left).trans (Q.isPushout.inr_desc _ _ e)))
  · rw [realize_post,d',sq.fac_right]

theorem reedy [Fibration p] : IsReedyFibration (restrict.map p) := by
  intro n
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro K L i hi
  constructor
  intro a b sq
  have q := congrArg (· ≫ pullback.fst _ _) sq.w
  have t := congrArg (· ≫ pullback.snd _ _) sq.w
  rw [Category.assoc, Category.assoc, relativeMatchingMap,pullback.lift_fst] at q
  rw [Category.assoc, Category.assoc, relativeMatchingMap,pullback.lift_snd] at t
  obtain ⟨d,l,m,e⟩ := lift (n := n) p i hi a (b ≫ pullback.fst _ _) (b ≫ pullback.snd _ _)
    q t (by rw [Category.assoc,Category.assoc,pullback.condition])
  refine CommSq.HasLift.mk' ⟨d,l,?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc,relativeMatchingMap,pullback.lift_fst]
    exact m
  · rw [Category.assoc,relativeMatchingMap,pullback.lift_snd]
    exact e

theorem restrict_fib [Fibration p] : Fibration (restrict.map p) :=
  (fib_iff _).mpr (reedy p)

theorem restrict_fibrant (X : Cubes.{u}) [IsFibrant X] :
    IsFibrant (restrict.obj X) :=
  (isFibrant_iff_of_isTerminal _ (terminalIsTerminal.isTerminalObj restrict.{u} _)).mpr
    (restrict_fib (terminal.from X))

end Chain
end RSTT.Triangulated
