import TriangulatedModel

/-! Independent clients over arbitrary diagram and universe levels. -/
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

namespace Client

variable {X E B : Cubes.{u}} (a : X ⟶ E) (p : E ⟶ B)

example [Fibration p] : Fibration (Identity.eval p) := Identity.fibration _ _ _ _

example [Fibration p] {D : Cubes.{u}} (q : D ⟶ Identity.Path p) [Fibration q]
    (d : E ⟶ D) (h : d ≫ q = Identity.refl p) :
    ∃ j : Identity.Path p ⟶ D, Identity.refl p ≫ j = d ∧ j ≫ q = 𝟙 _ :=
  Identity.induction p q d h

section
local instance : discrete.{u}.IsRightAdjoint := shapeDiscrete.isRightAdjoint

example :
    Identity.reflexivity (discrete.map p) (discrete.map a) ≫
      (Identity.idToModal p a a rfl flat_normal).hom =
      discrete.map (Identity.reflexivity p a) :=
  Identity.idToModal_refl p a flat_normal
end

section
local instance : sharp.{u}.IsRightAdjoint := discreteSharp.isRightAdjoint

example (b : X ⟶ E) (h : a ≫ p = b ≫ p) :
    Nonempty (Identity.space (sharp.map p) (sharp.map a) (sharp.map b)
      (Identity.induced p a b sharp h) ≅ sharp.obj (Identity.space p a b h)) :=
  ⟨Identity.idToModal p a b h sharp_normal⟩
end

example (f : X ⟶ B)
    (h : ∀ n, WeakEquivalence ((mapping (represent (Shape.cube n))).map f)) :
    WeakEquivalence f := (separate_maps f).mpr h

example (R : Resolution X) :
    WeakEquivalence ((mapping (represent (Shape.chain ⦋2⦌))).map R.unit) := simplex_maps R 2

example (f : X ⟶ B) (q : E ⟶ (Tiny.P 2).obj B) [Fibration q] :
    (sections (Tiny.witness 2 q) f).KanComplex ∧
    Nonempty (sections (Tiny.witness 2 q) f ≅ sections q ((Tiny.P 2).map f)) := by
  have := Tiny.fibration 2 q
  exact ⟨sections_kan _ _, ⟨dependentTranspose 2 q f⟩⟩

example {D A : Cubes.{u+1}} (d : D ⟶ A) [Fibration d] (h : Universe.IsSmall d) :
    ∃ (c : A ⟶ Universe.U.{u}) (g : D ⟶ Universe.Total.{u}),
      IsPullback g d Universe.generic c :=
  Universe.classify d h

example : IsFibrant Universe.Total.{u} := Universe.total_fibrant

example {D A : Cubes.{u+1}} (i : D ⟶ A) (t : trivialCofibrations _ i)
    (hD : Universe.CellSmall D) (hA : Universe.CellSmall A) (c : D ⟶ Universe.U.{u}) :
    ∃ b : A ⟶ Universe.U.{u}, i ≫ b = c :=
  Universe.extend_code i t hD hA c

example {P Q : Over B} [Fibration P.hom] [Fibration Q.hom] (f : P ⟶ Q)
    [WeakEquivalence f.left] (x : X ⟶ B) :
    trivialFibrations _ (pullback.fst x (Fibers.proof f)) :=
  Fibers.unique f x (Fibers.total x f)

open Universe in
example {D : Cubes.{u+1}} (a b : D ⟶ U.{u}) :
    ∃ e : D ⟶ Fibers.isEquiv Equivalences.idToEquiv,
      e ≫ Fibers.proof Equivalences.idToEquiv = prod.lift a b :=
  Equivalences.univalent D _

open Universe in
example : Diagonal.refl U.{u} ≫ Equivalences.idToEquiv.left ≫ Equivalences.witness = Maps.name :=
  Equivalences.refl_map

open Universe in
example {D T A : Cubes.{u+1}} (d : D ⟶ A) (q : T ⟶ D) (hd : HasCode d) (hq : HasCode q) :
    HasCode (Products.display d q) ∧ HasCode (q ≫ d) :=
  ⟨hd.pi hq, hd.sigma hq⟩

open Universe in
example {D A : Cubes.{u+1}} (d : D ⟶ A) (hd : HasCode d) :
    HasCode (Identity.eval d) ∧ trivialCofibrations _ (Identity.refl d) :=
  ⟨hd.diagonal.2.2, hd.diagonal.2.1⟩

open Universe in
example {D A : Cubes.{u+1}} (d : D ⟶ A) (hd : HasCode d) :
    ∃ r : Split.Replacement (Over.mk (discrete.map d)), Fibration r.q.hom := by
  obtain ⟨c,k,s⟩ := hd
  exact ⟨Modal.flatType s,(Modal.flatType s).fib⟩

open Universe.Split Modal in
example [Fibration p] (z : Over (sharp.obj (discrete.obj B))) :
    trivialCofibrations _ ((act (step sharp (factor discrete p).i)).app z).left :=
  flat_after p sharpStable z

open Universe in
example {D A : Cubes.{u+1}} {d : D ⟶ A} {k : D ⟶ Total.{u}} {c : A ⟶ Universe.U.{u}}
    (s : IsPullback k d generic c) (z : Over (sharp.obj (discrete.obj A))) :
    HasCode (Modal.flatType s).q.hom ∧
    trivialCofibrations _ ((Split.act (Modal.step sharp (Modal.flatType s).i)).app z).left :=
  ⟨Modal.flat_code s,Modal.flat_sharp s z⟩

example {D A : Cubes.{u+1}} (f : D ⟶ A) (c : A ⟶ Universe.U.{u}) :
    Modal.code Modal.flat Modal.flat_bounded (f ≫ c) =
      discrete.map f ≫ Modal.code Modal.flat Modal.flat_bounded c :=
  Modal.code_subst _ _ _ _

example (R : Resolution X) : Simplicial.IsSimp R.target := Simplicial.embedded _

example (R : Resolution X) [IsFibrant X] (h : Simplicial.IsSimp X) :
    Flat.Invertible R.unit := (Flat.internal_criterion R).mp h

example (R : Resolution X) (S : Resolution R.target) :
    WeakEquivalence S.unit := Simplicial.idempotent R S

example (R : Resolution X) [IsFibrant B] (h : Simplicial.IsSimp B) :
    Flat.Invertible ((MonoidalClosed.pre R.unit).app B) :=
  Flat.internal_out R h

example [IsFibrant X] (h : Flat.Invertible (Flat.constant X)) :
    ∃ g : (Flat.choose X).obj ⟶ X, (Flat.choose X).into ≫ g = counit.app X ∧
      Flat.Invertible g := Flat.intro5 _ h

example (R : Resolution X) :
    Flat.Invertible (Flat.push (Flat.choose _) (Flat.choose _)
      ((ihom (Flat.simplex 2)).map R.unit)) :=
  Flat.axiom7 R 2 _ _

open _root_.RSTT.Triangulated.Simplicial in
example (R : Resolution X) :
    Nonempty (⊤_ _ ⟶ Test.type R.target) ∧ trivialFibrations _ (Test.proof R.target) := by
  have := R.fibrant
  exact ⟨(Test.internal _).mpr (embedded _),Test.contractible _ (embedded _)⟩

open _root_.RSTT.Triangulated.Simplicial in
example (R : Resolution X) [IsFibrant X] (h : Nonempty (⊤_ _ ⟶ Test.type X)) :
    Flat.Invertible R.unit :=
  (Test.reflection_iff X R).mp h

open _root_.RSTT.Triangulated.Simplicial in
example {D : Cubes.{u+1}} [IsFibrant D] (d : Universe.CellSmall D) :
    Universe.HasCode (Test.proof D) :=
  Test.coded (Universe.small_of_cells _ d)

example [Fibration p] : Fibration (Reflect.family p).hom ∧ Reflect.Local (Reflect.family p).hom :=
  ⟨Reflect.relative p, Reflect.local_family p⟩

example :
    Flat.Invertible (Flat.push (Flat.choose _) (Flat.choose _)
      ((ihom (Flat.simplex 2)).map (Reflect.unit p).left)) :=
  Reflect.relative7 p 2 _ _

open Reflect.Codes in
example {D A : Cubes.{u+1}} {d : D ⟶ A} {k : D ⟶ Universe.Total.{u}}
    {a : A ⟶ Universe.U.{u}} (s : IsPullback k d Universe.generic a) :
    IsPullback (Reflect.change s ≫ tag) (Reflect.family d).hom Reflect.Codes.display (a ≫ reflect) :=
  decode_reflect s

open Reflect.Codes in
example : Nonempty (⊤_ _ ⟶ Simplicial.Test.type space.{u}) ∧
    trivialFibrations _ (Simplicial.Test.proof space.{u}) :=
  ⟨internal, contractible⟩

example : Flat.Invertible
    ((MonoidalClosed.pre (Reflect.η.app Universe.U.{u})).app Reflect.Codes.space.{u}) :=
  Reflect.Codes.hat_universal

example {A : Cubes.{u+1}} (s : Universe.HasCode (terminal.from A)) :
    Universe.HasCode (terminal.from ((Tiny.R 1).obj A)) :=
  Transpose.at_level 1 A s

example (A D : Cubes.{u}) :
    ∃ g : (Flat.choose (Flat.Hom D ((Tiny.R 2).obj A))).obj ⟶
        (Flat.choose (Flat.Hom ((Tiny.P 2).obj D) A)).obj,
      (Flat.choose _).into ≫ g = Transpose.rawMap 2 A D ≫ (Flat.choose _).into ∧
      Flat.Invertible g :=
  Transpose.axiom8 2 A D _ _

section
open Context Context.Locked Context.ModeAction RSTT.LICS
variable {Γ Δ : Cubes.{u+1}} (A : Family ((lock Mode.flat).obj Γ)) (h : A.d.Bounded)
  (s t : A.Value)

example : (decode ((smallIsEquiv .flat A h s t).classify
    (smallIsEquiv_bounded .flat A h s t))).Value :=
  (smallIsEquiv .flat A h s t).quoteTerm _ (smallAxiom3 .flat A h s t)

example (f : Δ ⟶ Γ) :
    (smallAxiom3 .flat (subst .flat A f) h (substitute s (shapeLock.map f))
      (substitute t (shapeLock.map f))).val = f ≫ (smallAxiom3 .flat A h s t).val :=
  smallAxiom3_subst .flat A h s t f

example : WeakEquivalence (onPaths .flat A _ _ s t (smallAction .flat A h)) :=
  onPaths_weak .flat A _ _ s t _

example : applyPath .flat A _ _ s s (smallAction .flat A h)
    ((smallBox .flat A h).refl (introAt .flat A _ s)) =
    introAt .flat (A.identity s s) (boundedFactor .flat _ h.identity) (A.refl s) :=
  apply_refl .flat A _ _ s _

end

section
open Crisp Context

example {K : SSet.{u}} (A : Fam K) :
    axiom8_adjunction.counit.app A = Crisp.powerIso.inv.app _ ≫ ε 1 A :=
  Crisp.counit A

example {K : SSet.{u}} (D A : Fam K)
    (S : Universe.Split.Replacement (raw (src 1 D A)))
    (T : Universe.Split.Replacement (raw (tgt 1 D A)))
    (x : X ⟶ constant.obj K) :
    trivialFibrations _ (pullback.fst x (Fibers.proof (forward 1 D A S T))) :=
  (Crisp.internal 1 D A S T (forward_beta 1 D A S T) x).2

variable {Γ Δ : Cubes.{u+1}} (c d : (universeType (shapeLock.obj Γ)).Value)

example (f : Δ ⟶ Γ) :
    Generic.choose 1 (Context.change c (shapeLock.map f)) =
      Context.change (Generic.choose 1 c) (shapeLock.map f) :=
  Generic.choose_subst 1 c f

example (f : Δ ⟶ Γ) :
    (Generic.proof 1 (Context.change c (shapeLock.map f)) (Context.change d (shapeLock.map f))).val =
      f ≫ (Generic.proof 1 c d).val :=
  Generic.proof_pull 1 c d f

example : trivialFibrations _ (Generic.proposition 1 c d).projection :=
  Generic.equivalence 1 c d

example :
    ∃ t : ((Crisp.R 1).obj Generic.A.{u}).left ⟶ Universe.Total.{u},
      ∃ r : constant.obj Generic.pairs.{u} ⟶ Universe.U.{u},
        IsPullback t ((Crisp.R 1).obj Generic.A).hom Universe.generic r ∧
          Generic.parameter c d ≫ r = (Generic.choose 1 c).val :=
  Generic.represents 1 c d

end

section
open Crisp Crisp.Tests
variable {K : SSet.{u+1}} {A D : Fam K} (hA : Universe.HasCode A.hom)
    (hD : Universe.HasCode D.hom) (f : A ⟶ D)

example [Fibration A.hom] : predicate (line A) ⟶ predicate (output A (factor A hA)) :=
  implication5 hA

example : Universe.HasCode (all (cubes f (cubesChosen hA) (cubesChosen hD))).hom :=
  cube_code f hA hD

example : all (cubes f (cubesChosen hA) (cubesChosen hD)) ⟶ predicate f :=
  implication6 f hA hD

example [Fibration A.hom] [Fibration D.hom] {Γ : Cubes.{u+1}} (x : Γ ⟶ constant.obj K) :
    At f x ↔ ∀ n, At (Crisp.Tests.push (post (Shape.cube n) f)
      (cubesChosen hA n) (cubesChosen hD n)) x :=
  relative6 f x _ _

example : Over.mk (𝟙 (constant.obj K)) ⟶
    all (simplices A (simplicesChosen hA) (simplicesChosen (Reflect.family_code hA))) :=
  tuple7 hA

end

section
open Crisp.Spec.Package

example : (specification 1 (⊤_ Cubes.{u+1})).Value := Crisp.Spec.Package.closed 1

example : sectionMap.{u} 1 ≫ (Crisp.Spec.Package.model 1).q.hom = 𝟙 _ := section_over 1

example {Γ : Cubes.{u+1}} (a : (inputs Γ).Value) :
    (applied 1 a).val = shapeDiscrete.homEquiv Γ Universe.U a.val ≫
      tuple 1 ≫ (Crisp.Spec.Package.model 1).i.left :=
  Crisp.Spec.Package.beta 1 a

example {Γ Δ : Cubes.{u+1}} (a : (inputs Γ).Value) (f : Δ ⟶ Γ) :
    (applied 1 (Context.change a (shapeLock.map f))).val = f ≫ (applied 1 a).val :=
  applied_pull 1 a f

example {Γ : Cubes.{u+1}} (x : Γ ⟶ constant.obj Crisp.Generic.names.{u}) :
    trivialCofibrations _ ((Universe.Split.act (Crisp.Spec.Package.model 1).i).app (Over.mk x)).left :=
  Crisp.Spec.Package.stable 1 x
end

section
open Simplicial.Family
variable [Fibration p]

example : (∃ a : B ⟶ type p, a ≫ proof p = 𝟙 _) ↔
    WeakEquivalence (Reflect.unit p).left :=
  Simplicial.Family.internal p

example : trivialFibrations _ (proof (Reflect.family p).hom) := by
  have := Reflect.relative p
  exact contractible _ (Reflect.local_family p)

example {D : Cubes.{u}} (d : D ⟶ B) (h : ∃ a : B ⟶ type p, a ≫ proof p = 𝟙 _) :
    trivialFibrations _ (proof (pullback.fst d p)) := by
  have : Fibration (pullback.fst d p) :=
    (fibration_iff _).mpr ((fibrations _).of_isPullback
      (IsPullback.of_hasPullback d p).flip (mem_fibrations p))
  exact contractible _ (Reflect.pull (IsPullback.of_hasPullback d p).flip ((internal p).mp h))

example : Universe.HasCode (proof Universe.generic.{u}) := by
  have := Universe.fibration.{u}
  exact Simplicial.Family.coded Universe.small

end

section

example {D : Cubes.{u}} (q : D ⟶ (Reflect.family p).left) [Fibration q]
    (h : ∃ s : (Reflect.family p).left ⟶ Simplicial.Family.type q,
      s ≫ Simplicial.Family.proof q = 𝟙 _)
    (a : E ⟶ D) (w : a ≫ q = (Reflect.unit p).left) :
    ∃ (g : (Reflect.family p).left ⟶ D) (_ : g ≫ q = 𝟙 _)
      (e : ((Reflect.unit p).left ≫ g) ≫ q = a ≫ q)
      (d : E ⟶ Identity.space q ((Reflect.unit p).left ≫ g) a e),
      d ≫ Identity.over q ((Reflect.unit p).left ≫ g) a e = 𝟙 _ :=
  Reflect.induction p q ((Simplicial.Family.internal q).mp h) a w

open MonoidalClosed in
example [Fibration p] (h : Reflect.Local p)
    (P : internalHom.PullbackObjObj (Reflect.replacement (Reflect.η.app X)).i p) :
    trivialFibrations _ P.π := by
  have := Reflect.counit X
  exact Reflect.strict _ p h P

example [Fibration p] : Reflect.Model.fib (Reflect.family p).hom :=
  (Reflect.Model.fib_iff _).mpr ((Reflect.localized _).mpr
    ⟨Reflect.relative p,Reflect.local_family p⟩)

example {q : X ⟶ B} (w : a ≫ p = q) (h : Reflect.Model.fib p) (l : Reflect.Model.fib q) :
    Reflect.Model.weak a ↔ WeakEquivalence a :=
  Reflect.Model.detect w l h

local instance : ModelCategory Cubes.{u} := Reflect.Model.structureOn

example : Fibration p ↔ Reflect.LocalFibration p := Reflect.Model.fibrations_iff p
example : WeakEquivalence (Reflect.unit p).left := by
  have := Reflect.relative_unit_iso p
  exact (Reflect.Model.equivalences _).mpr inferInstance
example : IsRightProper Cubes.{u} := Reflect.Model.right_proper
example : Reflect.Model.adjunction.{u}.leftDerived.IsEquivalence := Reflect.Model.left
example : Reflect.Model.adjunction.{u}.rightDerived.IsEquivalence := Reflect.Model.right
end

section
open Context
variable {Γ Δ : Cubes.{u}} (A : Context.Family Γ)
    (M : Context.Family A.reflection.total) (h : M.isSimp.Value)
    (a : (M.pull A.insertion).Value) (f : Δ ⟶ Γ)

example : Nonempty A.isSimp.Value ↔ WeakEquivalence A.insertion := A.insertion_iff
example : (A.pull f).reflection = A.reflection.pull f := A.reflection_pull f
example : trivialFibrations _ (A.pull f).reflection.isSimp.projection :=
  (A.pull f).reflection.isSimp_contractible (A.pull f).reflected

example : M.Value := Reflection.elim A M h a

example : ((M.pull A.insertion).identity
    (substitute (Reflection.elim A M h a) A.insertion) a).Value :=
  Reflection.beta A M h a

example : Reflection.elim (A.pull f) (Reflection.reindex A M f)
    (Reflection.witness A M h f) (Reflection.premiseAt A M a f) =
      substitute (Reflection.elim A M h a) (A.reflection.lift f) :=
  Reflection.elim_pull A M h a f

example : (Reflection.beta (A.pull f) (Reflection.reindex A M f)
    (Reflection.witness A M h f) (Reflection.premiseAt A M a f)).val =
      A.lift f ≫ (Reflection.beta A M h a).val := Reflection.beta_pull A M h a f

example {Γ : Cubes.{u+1}} (A : Context.Family Γ) (b : A.d.Bounded) :
    (universeType Γ).Value := A.reflection.isSimp.classify b.reflection.isSimp

end

section
open Context.SimplicialUniverse
variable {Γ Δ : Cubes.{u+1}}

example : Nonempty (type Γ).isSimp.Value := simplicial Γ

example : (type Γ).Value ≃ (Γ ⟶ Simplicial.Codes.space) := terms Γ

example (f : Δ ⟶ Γ) (a : (type Γ).Value) :
    decodeTerm (change a f) = (decodeTerm a).pull f := decode_pull a f

example (a : (Context.universeType Γ).Value) :
    (decodeTerm (reflectTerm a)).isSimp.Value := proofTerm _

example (p : Δ ⟶ Γ) : (∃ (a : (type Γ).Value) (k : Δ ⟶ Universe.Total.{u}),
    IsPullback k p Universe.generic (decodeTerm a).name) ↔
      Universe.IsSmall p ∧ Reflect.Model.fib p := classified p

example (h : Reflect.Model.fib p) : Reflect.Model.fib (Identity.eval p) :=
  Reflect.Model.identity p h

example [Fibration p] (h : Reflect.Model.fib a) :
    Reflect.Model.fib (Products.display p a) := Reflect.Model.pi p a h

end

section
open HomotopyPushout Universe Universe.Split
variable {C : Cubes.{u+1}} {A L R : Over C} (f : A ⟶ L) (g : A ⟶ R)

example (a : HasCode A.hom) (l : HasCode L.hom) (r : HasCode R.hom) :
    ∃ Q : Replacement (rawSum f g), HasCode Q.q.hom ∧
      ∀ x : Over C, trivialCofibrations _ ((act Q.i).app x).left :=
  bounded_sum f g a l r

example (Q : Replacement (rawSum f g)) :
    ∃ e : A.left ⟶ Identity.space Q.q.hom (src f g Q) (tgt f g Q) (path_over f g Q),
      e ≫ Identity.over Q.q.hom (src f g Q) (tgt f g Q) (path_over f g Q) = 𝟙 _ ∧
      e ≫ Identity.value Q.q.hom (src f g Q) (tgt f g Q) (path_over f g Q) =
        MonoidalClosed.curry (pathMap f g Q) :=
  ⟨gluePath f g Q,gluePath_base f g Q,gluePath_value f g Q⟩

end

section
open HomotopyPushout HomotopyPushout.Section Universe.Split
variable {C : Cubes.{u}} {A L R : Over C} [Fibration A.hom] [Fibration L.hom]
    [Fibration R.hom] (f : A ⟶ L) (g : A ⟶ R) (Q : Replacement (rawSum f g))
    (M : Over Q.q.left) [Fibration M.hom] (K : Over C)

example : (K ⟶ atMap Q.i M) ≃ Datum f g Q M K := presentation f g Q M K

example (d : Datum f g Q M K) :
    ∃ h : K ⟶ allSections M,
      h ≫ Section.restrict (inl f g Q) M = d.l ∧
      h ≫ Section.restrict (inr f g Q) M = d.r ∧
      (unfoldCyl K A).hom ≫ sub K (joint f g ≫ Q.i) ≫ run M h = d.track := by
  obtain ⟨h,w⟩ := eliminate f g Q M d
  exact ⟨h,by rw [← restrict_left f g Q M K,w],by rw [← restrict_right f g Q M K,w],
    by rw [← restrict_track f g Q M K,w]⟩

example : ∃ w : C ⟶ Fibers.isEquiv (Section.restrict Q.i M),
    w ≫ Fibers.proof (Section.restrict Q.i M) = 𝟙 _ :=
  geometric_witness f g Q M

end

section
open HomotopyPushout.Transport
variable {C T D W : Cubes.{u}} (r : T ⟶ C) (q : D ⟶ T) [Fibration r] [Fibration q]

example (x : W ⟶ Frame r q) :
    WeakEquivalence ((Universe.Split.act (action r q (carry r q)).map).app (Over.mk x)).left :=
  action_reindexed r q _ _ x

example (s : T ⟶ D) (h : s ≫ q = 𝟙 T) :
    Identity.refl r ≫ apd r q s (carry r q) h (action r q (carry r q)) =
      s ≫ Route.constantPath (fixed_based r q (carry r q)) :=
  apd_beta r q s h _ _

example (x : W ⟶ Frame r q) :
    Fibration (equalityOver r q (carry r q) x) := Identity.fibration _ _ _ _

end

section
open HomotopyPushout HomotopyPushout.Transport HomotopyPushout.Branches
variable {C : Cubes.{u}} {A L R : Over C} [Fibration A.hom] [Fibration L.hom]
    [Fibration R.hom] (f : A ⟶ L) (g : A ⟶ R) (Q : Universe.Split.Replacement (rawSum f g))
    (M : Over Q.q.left) [Fibration M.hom] (c : Carry Q.q.hom M.hom) (a : Action Q.q.hom M.hom c)

example : ∃ w : C ⟶ Fibers.isEquiv (restriction f g Q M c a),
    w ≫ Fibers.proof (restriction f g Q M c a) = 𝟙 _ :=
  Branches.equivalence f g Q M c a

example {W : Cubes.{u}} (x : W ⟶ C) :
    trivialFibrations _ (pullback.fst x (Fibers.proof (restriction f g Q M c a))) :=
  Branches.witnesses _ _ _ _ _ _ x

example {K : Over C} (h : K ⟶ Section.allSections M) :
    jointResult f g Q M c a h = jointLift f g Q M h ≫ a.map.left ∧
    jointLift f g Q M h ≫ Route.path Q.q.hom M.hom (Transport.along Q.q.hom M.hom) =
      MonoidalClosed.curry ((unfoldCyl K A).hom ≫ sub K (joint f g ≫ Q.i) ≫ Section.run M h) :=
  ⟨action_value _ _ _ _ _ _ _,lift_value _ _ _ _ _⟩

end

section
open HomotopyPushout
variable {C : Cubes.{u+1}} {A L R : Over C}

example (f : A ⟶ L) (g : A ⟶ R) (a : Universe.HasCode A.hom) (l : Universe.HasCode L.hom)
    (r : Universe.HasCode R.hom) :
    ∃ x : C ⟶ Spans.base.{u}, Nonempty (Spans.Realizes f g x) ∧
      Universe.HasCode (pullback.fst x Spans.pushout.replacement.q.hom) := by
  obtain ⟨x,h⟩ := Spans.all_spans f g a l r
  exact ⟨x,h,x ≫ Spans.code,_,Spans.at_span x⟩

example : Rule.Term (Rule.gluing Spans.f.{u} Spans.g Spans.pushout.replacement) :=
  Spans.gluing

example : Rule.Term (Rule.allMotives Spans.f.{u} Spans.g Spans.pushout.replacement) :=
  Spans.pushout.all

example : trivialFibrations _ (Rule.allMotives Spans.f.{u} Spans.g Spans.pushout.replacement) :=
  Spans.witnesses

example (T K : Over C) (M : Over (pullback K.hom T.hom)) (h : Universe.HasCode M.hom) :
    ∃ (a : K ⟶ Motive.names T) (b : M.left ⟶ (Motive.genericMotive T).left),
      IsPullback b M.hom (Motive.genericMotive T).hom (Universe.Split.changeBase a T) :=
  Motive.classified T K M h

end

section
open HomotopyPushout HomotopyPushout.VariableGlue
variable {C D : Cubes.{u+1}} (x : C ⟶ Spans.base.{u})

example : Rule.Term (VariableGlue.sum Spans.f.{u} Spans.g Spans.pushout.replacement) :=
  VariableGlue.term _ _ _

example :
    trivialFibrations _ (pullback.fst (VariableGlue.choice Spans.f.{u} Spans.g Primitive.Q).left
      (VariableGlue.all Spans.f Spans.g Primitive.Q)) :=
  selected_trivial _ _ _

example : (Primitive.signature C).Value := Primitive.operation C

example : ((Primitive.spanType C).app (Primitive.motive C) (Primitive.operation C)
    (Primitive.spanTerm C x)).val = (Primitive.atSpan C x).val :=
  Primitive.application C x

example :
    ((Primitive.G.pull x).first (Primitive.P.pull (Primitive.G.lift x)) (Primitive.atSpan C x)).val =
      x ≫ Spans.gluing.val := Primitive.fst_value C x

example :
    ((Primitive.G.pull x).second (Primitive.P.pull (Primitive.G.lift x)) (Primitive.atSpan C x)).val =
      x ≫ (SplitRule.lambda Spans.f Spans.g Primitive.Q).val :=
  Primitive.snd_value C x

example (k : D ⟶ C) : (Primitive.operation D).val = k ≫ (Primitive.operation C).val :=
  Primitive.operation_change C k

end

section
open HomotopyPushout HomotopyPushout.Primitive.Inputs
variable (C D : Cubes.{u+1}) (z : C ⟶ Spans.base.{u}) (k : C ⟶ D)

example (x y : D ⟶ Universe.U.{u}) :
    IsPullback (Context.Arrows.arrow x y) (Context.Arrows.arr x y).projection
      Universe.Maps.ends (prod.lift x y) :=
  Context.Arrows.cartesian x y

example : IsPullback (names D) (drop D) (terminal.from _) (terminal.from D) :=
  Primitive.Inputs.cartesian D

example : (Primitive.Inputs.type D).Value := curried D

example : (evaluate D z k (curried D)).val = z ≫ Primitive.value.val :=
  congrArg Subtype.val (apply_curried D z k)

example : (evaluate D z k (curried D)).val = (Primitive.atSpan C z).val :=
  (grouped D z k).trans (Primitive.application C z)

example (E : Cubes.{u+1}) (h : E ⟶ C) :
    (evaluate D (h ≫ z) (h ≫ k) (curried D)).val = h ≫ (evaluate D z k (curried D)).val :=
  evaluate_change D z k _ h

end

section
open HomotopyPushout HomotopyPushout.Primitive HomotopyPushout.Primitive.Constructors
example : (Context.universeType Spans.base.{u}).Value := Constructors.pushout

example : (Context.Arrows.arr leftName.{u} Spans.code).Value := Constructors.left

example : (Context.Arrows.arr rightName.{u} Spans.code).Value := Constructors.right

example : (center.{u}.pi (T.identity Constructors.start Constructors.finish)).Value := glue

example : IsPullback glueTag.{u} G.d.p glueType.d.p glueType.name :=
  glue_square

example :
    Identity.unroll Universe.generic.{u} (center.body path glue).val =
      pathMap Spans.f Spans.g Q ≫ Spans.pushout.classify :=
  Constructors.trace

end

section
open HomotopyPushout HomotopyPushout.Primitive
variable (C D : Cubes.{u+1}) (z : C ⟶ Spans.base.{u}) (k : C ⟶ D)

example : IsIso Motives.joint.{u} := Motives.joint_iso
example : IsIso Motives.selectedArg.{u} := Motives.selected_iso

example (v : Motives.applied.{u}.Value) :
    (Motives.applied.app Motives.result Motives.lambda v).val ≫
      Fibers.proof Motives.restriction = Motives.applied.graph v ≫ Motives.bodyParam :=
  Motives.proves v

example : (Inputs.signatureOf D
    (Constructors.glueType.sigma (Motives.D.pi Motives.predicate))).Value :=
  Motives.pushElim D

example :
    (Constructors.glueType.pull z).first
      (Motives.body.pull (Constructors.glueType.lift z)) (Motives.appliedSum D z k) =
        Context.substitute Constructors.glue z := Motives.first D z k

example :
    ((Constructors.glueType.pull z).second
      (Motives.body.pull (Constructors.glueType.lift z)) (Motives.appliedSum D z k)).val =
        z ≫ Motives.lambda.val := Motives.second D z k
end

section
open Context Context.Russell
variable {C D : Cubes.{u+1}} {g : FlatParameters.Env} {G : Scope.Frame g C}
  {a b c f h : TT.Expr} {x y z : (universeType C).Value}
  {l : (Arrows.arr x.val y.val).Value} {r : (Arrows.arr x.val z.val).Value}

example : Russell.Elab (.tm G (.basic (.pushElim 0)) (TT.Induction.pushout 0 0)
    (OpenSpan.primitiveType C) (OpenSpan.primitive C)) :=
  .pushElim

example (ha : Russell.Elab (.tm G a (.univ 0) (universeType C) x))
    (hb : Russell.Elab (.tm G b (.univ 0) (universeType C) y))
    (hc : Russell.Elab (.tm G c (.univ 0) (universeType C) z))
    (hf : Russell.Elab (.tm G f (TT.Expr.fn a b) (Arrows.arr x.val y.val) l))
    (hh : Russell.Elab (.tm G h (TT.Expr.fn a c) (Arrows.arr x.val z.val) r)) :
    FlatParameters.Judges g (.one .fst (RawPush.term a b c f h)) (RawPush.pathsAt a b c f h) ∧
    FlatParameters.Judges g (.two .right f h) (TT.Expr.fn c (.two .pushout f h)) := by
  obtain ⟨_,_,right,first,_⟩ := ha.openPushout hb hc hf hh
  exact ⟨first.forget,right.forget⟩

example (k : D ⟶ C) : (OpenSpan.primitive D).val = k ≫ (OpenSpan.primitive C).val :=
  OpenSpan.primitive_change k

example (k : D ⟶ C) :
    (OpenSpan.secondTerm (k ≫ x.val) (k ≫ y.val) (k ≫ z.val)
      (Arrows.substituteMap _ _ l k) (Arrows.substituteMap _ _ r k)).val =
        k ≫ (OpenSpan.secondTerm x.val y.val z.val l r).val :=
  OpenSpan.change_second _ _ _ _ _ _

end

section
open Context Context.ModeAction Context.Locked
variable {C D : Cubes.{u+1}} {g : FlatParameters.Env} {G : Scope.Frame g C}
  {a x y : TT.Expr} {A : Context.Family ((lock .flat).obj C)} {h : A.d.Bounded}
  {u v : A.Value}

example (ha : Russell.Elab (.ty (g := g.lock .flat) (G.locked .flat) a A h))
    (hx : Russell.Elab (.tm (g := g.lock .flat) (G.locked .flat) x a A u))
    (hy : Russell.Elab (.tm (g := g.lock .flat) (G.locked .flat) y a A v)) :
    FlatParameters.Judges g (.two .flatId x y) (FlatParameters.axiom3 0 a x y) ∧
    trivialFibrations _ (smallIsEquiv .flat A h u v).projection := by
  obtain ⟨proof,_,contractible⟩ := ha.flatAction hx hy
  exact ⟨proof.forget,contractible⟩

example : out A h (introSmall A h u) = substitute u ((key accessFlat).app C) :=
  out_beta _ _ _

example (k : D ⟶ C) :
    (flatPathMap (subst .flat A k) h (substitute u ((lock .flat).map k))
      (substitute v ((lock .flat).map k))).val = k ≫ (flatPathMap A h u v).val :=
  flatPathMap_pull _ _ _ _ _

example (B : Context.Family ((lock .flat).obj C)) (w : B.d.Bounded)
    (f : (Mapping.fn .flat A B).Value) :
    Russell.atArgument (smallBox .flat A h) (smallBox .flat B w)
      (Mapping.action .flat A B (flatDisplay A.d h) (flatDisplay B.d w) f) (introSmall A h u) =
      introSmall B w (Russell.atArgument A B f u) :=
  Russell.map_beta

end

section
open Context
variable {C D : Cubes.{u+1}} (a b : (universeType (shapeLock.obj C)).Value)

example (k : D ⟶ C) :
    (A8.eps (Context.change a (shapeLock.map k))).val = k ≫ (A8.eps a).val :=
  A8.eps_change _ _

example (k : D ⟶ C) :
    (A8.action (Context.change a (shapeLock.map k)) (Context.change b (shapeLock.map k))).val =
      k ≫ (A8.action a b).val :=
  A8.action_change _ _ _

example : WeakEquivalence (A8.inducedAction a b).left ∧
    (A8.inducedAction a b).left ≫ (A8.targetBox a b).coord =
      ((A8.sourceBox a b).body _ (A8.action a b)).val ∧
    trivialFibrations _ (A8.equivalence a b).projection :=
  ⟨A8.equivalent _ _,A8.induced_body _ _,A8.contractible _ _⟩

example : (A8.domain a b).total ≅ (arrow (decode b) (A8.repr (A8.again a))).total :=
  (A8.domainPresentation a b).toTotal

example : (A8.codomain a b).total ≅ (arrow (A8.pow (decode b)) (decode a)).total :=
  (A8.codomainPresentation a b).toTotal

end

section
open Context Russell Russell.CrispPair
variable {C : Cubes.{u+1}} {g : FlatParameters.Env} (G : Scope.Frame g C)

example (h : Russell.Elab (.ctx G)) :
    Russell.Elab (.ctx (g := two g) (frame G)) ∧
      FlatParameters.Judges (two g) (.two .tiny (.var 1) (.var 0))
        (FlatParameters.axiom8 (.var 1) (.var 0)) ∧
      trivialFibrations _ (A8.equivalence (source G) (target G)).projection :=
  ⟨context G h,(result G).2.1.forget,(result G).2.2⟩

example :
    Russell.Elab (.tm (g := two g) (frame G) (.one .eps (.var 1))
      (TT.Expr.fn (TT.Expr.power (.one .repr (.var 1))) (.var 1))
      (A8.epsType (source G)) (A8.eps (source G))) :=
  (CrispPair.left G).eps

end

section
open Context
variable {C D : Cubes.{u+1}} {g : FlatParameters.Env} {G : Scope.Frame g C}
    {a b f x y p : TT.Expr} {A B : Context.Family C} {h : A.d.Bounded}
    {v : (arrow A B).Value} {s t : A.Value} {w : (A.identity s t).Value}

example (k : D ⟶ C) :
    (FunctionPath.ap (A.pull k) (B.pull k) (FunctionPath.replace A B v k)
      (substitute s k) (substitute t k) (A.pathChange s k t w)).val =
      k ≫ (FunctionPath.ap A B v s t w).val :=
  FunctionPath.change A B v s t w k

example (hf : Russell.Elab (.tm G f (TT.Expr.fn a b) (arrow A B) v))
    (hx : Russell.Elab (.tm G x a A s)) :
    FlatParameters.Conv (.two .ap f (.one .refl x)) (.one .refl (.two .app f x)) ∧
    FlatParameters.Judges g (.two .ap f (.one .refl x))
      (.two .ident (.two .app f x) (.two .app f x)) :=
  ⟨(hf.apRefl hx).1,(hf.apRefl hx).2.1.forget⟩

example (ha : Russell.Elab (.ty G a A h)) (hx : Russell.Elab (.tm G x a A s))
    (hy : Russell.Elab (.tm G y a A t))
    (hp : Russell.Elab (.tm G p (.two .ident x y) (A.identity s t) w)) :
    FlatParameters.Judges g p (.two .ident (Russell.redex a x) (Russell.redex a y)) ∧
    Russell.Elab (.tm G p (.two .ident x y) (A.identity s t) w) :=
  ⟨(ha.expandPath hx hy hp).forget,ha.convertPath hx hy (ha.expandPath hx hy hp)⟩

end

section
open HomotopyPushout Binary
variable {C : Cubes.{u+1}} (L R : Over C) (Q : Universe.Split.Replacement (Binary.raw L R))
    (M : Over Q.q.left) [Fibration L.hom] [Fibration R.hom] [Fibration M.hom]

example : trivialFibrations _ (Binary.restriction L R Q M).left :=
  Binary.trivial L R Q M

example : Binary.restriction L R Q M ≫ Binary.l L R Q M =
    HomotopyPushout.Section.restrict (Binary.inl L R Q) M ∧
    Binary.restriction L R Q M ≫ Binary.r L R Q M =
      HomotopyPushout.Section.restrict (Binary.inr L R Q) M :=
  ⟨Binary.left_beta L R Q M,Binary.right_beta L R Q M⟩

example (K : Over C) :
    Binary.inl (Substitution.arg K L) (Substitution.arg K R) (Binary.pull L R Q K) =
      Substitution.arrow K (Binary.inl L R Q) :=
  Binary.inl_change L R Q K

example : (Binary.Rule.type L R Q).Value := Binary.Rule.term L R Q

example (m : (Binary.Rule.args L R Q).Value) :
    ((Binary.Rule.args L R Q).app (Binary.Rule.selectedProof L R Q)
      (Binary.Rule.abstraction L R Q) m).val = (Binary.Rule.args L R Q).graph m ≫
      (Binary.Rule.exists_witness L R Q).choose :=
  Binary.Rule.apply_beta L R Q m

end

section
open Context
open HomotopyPushout.Binary.Universal
variable {C D : Cubes.{u+1}} {g : FlatParameters.Env} {G : Scope.Frame g C}
    {a b c d : TT.Expr} {x y : (universeType C).Value}

example (k : D ⟶ C) :
    (proofTerm (Context.change x k) (Context.change y k)).val = k ≫ (proofTerm x y).val :=
  proof_change x y k

example (ha : Russell.Elab (.tm G a (.univ 0) (universeType C) x))
    (hb : Russell.Elab (.tm G b (.univ 0) (universeType C) y))
    {s : (decode x).Value} {t : (decode y).Value}
    (hc : Russell.Elab (.tm G c a (decode x) s))
    (hd : Russell.Elab (.tm G d b (decode y) t)) :
    FlatParameters.Judges g (.two .app (.one .fst (RawSum.term a b)) c) (.two .sum a b) ∧
    FlatParameters.Judges g (.two .app (.one .fst (.one .snd (RawSum.term a b))) d) (.two .sum a b) :=
  ⟨(ha.sumInputs hb hc hd).1.forget,(ha.sumInputs hb hc hd).2.forget⟩

example (ha : Russell.Elab (.tm G a (.univ 0) (universeType C) x))
    (hb : Russell.Elab (.tm G b (.univ 0) (universeType C) y)) :
    FlatParameters.Judges g (.one .snd (.one .snd (RawSum.term a b)))
      (TT.Expr.subst 0 (.one .fst (.one .snd (RawSum.term a b)))
        (TT.Expr.subst 1 ((TT.Expr.one .fst (RawSum.term a b)).wk 0) (RawSum.E' a b))) :=
  (ha.sumEvidence hb).forget

end

section
open Truncation HomotopyPushout.Section
variable {D : Cubes.{u}} {A X K : Over D} (i : A ⟶ X) (M : Over X.left)
  [Fibration A.hom] [Fibration X.hom] [Fibration M.hom]

example (p : D ⟶ E) [Fibration p] : Fibration (inclusion p) ∧ Mono (inclusion p) ∧ Epi (inc p) :=
  ⟨inferInstance,inferInstance,inferInstance⟩

example [Epi i.left] (m : K ⟶ allSections (X := X) (mere M.hom)) :
    ∃ z : K.left ⟶ Fibers.isEquiv (restrict i M), z ≫ Fibers.proof (restrict i M) = K.hom :=
  along_epi i M m

example {V : Cubes.{u+1}} (F : Over V) [Fibration F.hom] : (Rule.type F).Value := Rule.term F

example {V : Cubes.{u+1}} (F : Over V) [Fibration F.hom] (h : (Rule.assumptions F).Value) :
    ((Rule.assumptions F).app _ (Rule.implication F) h).val =
      h.val ≫ (Rule.exists_witness F).choose :=
  Rule.apply_beta F h

end

section
open Context
open Truncation.Universal
variable {C D : Cubes.{u+1}} {g : FlatParameters.Env} {G : Scope.Frame g C}
    {a b : TT.Expr} {x : (universeType C).Value}

example (k : D ⟶ C) :
    (proofTerm (Context.change x k)).val = k ≫ (proofTerm x).val := proof_change x k

example (ha : Russell.Elab (.tm G a (.univ 0) (universeType C) x))
    {s : (decode x).Value} (hb : Russell.Elab (.tm G b a (decode x) s)) :
    FlatParameters.Judges g (.two .app (RawTrunc.first a) b) (.one .trunc a) ∧
    FlatParameters.Judges g (.one .fst (RawTrunc.both a)) (RawTrunc.property a) ∧
    FlatParameters.Judges g (.one .snd (RawTrunc.both a)) (RawTrunc.evidence a) :=
  ⟨(ha.truncInput hb).forget,ha.truncMere.forget,ha.truncEvidence.forget⟩

example (c : TT.Basic) (h : Russell.levelZero c) :
    ∃ z : A2.Term C, Russell.Elab (.tm G (.basic c) (TT.basicType c 0) z.type z.term) :=
  Russell.constants G c h

end

section
open Context
variable {C : Cubes.{u+1}} {g : FlatParameters.Env} (G : Scope.Frame g C)

example (x : (universeType C).Value) :
    IsIso (Truncation.Universal.induced (Truncation.Universal.trunc x)) ∧
    trivialFibrations _ (pullback.fst (Truncation.Universal.trunc x).val
      (Truncation.mere Universe.generic).hom) :=
  ⟨Truncation.Universal.idempotent x,Truncation.Universal.mere_after x⟩

example {A : Context.Family C} {h : A.d.Bounded} {a c : TT.Expr}
    (ha : Russell.Elab (.ty G a A h)) (t : (decode (A.classify h)).Value) :
    Russell.Elab (.tm G c a (decode (A.classify h)) t) ↔
    Russell.Elab (.tm G c a A (A.unquoteTerm h t)) := ha.value_iff t

example :
    let z := TT.Expr.two .sum (.basic .unit) (.basic .empty)
    let u := Russell.either (.basic .unit) (.basic .empty) (.basic .star)
    FlatParameters.Judges g (Russell.inhabit z u) (.one .trunc z) := by
  obtain ⟨_,_,e⟩ := Russell.unit_or_empty G
  exact e.forget

end

section
open Context Context.ModeAction Context.Locked Context.Locked.Transport
variable {Γ Δ : Cubes.{u+1}} (A : Context.Family ((lock .flat).obj Γ))
  (h : A.d.Bounded) (k : Δ ⟶ Γ)

example :
    lift .flat A k ≫ (raw .flat A h).hom =
      (raw .flat (subst .flat A k) h).hom ≫ codedLift .flat A h k :=
  natural .flat A h k

example (R : Factor .flat A) (S : GenericFactor.{u} .flat) (s : A.Value) :
    WeakEquivalence (boxMap .flat A h R S) ∧
    (boxAt .flat A R).graph (introAt .flat A R s) ≫ boxMap .flat A h R S =
      (boxAt .flat (coded .flat A h) S).graph
        (introAt .flat (coded .flat A h) S (A.quoteTerm h s)) := by
  refine ⟨box_weak _ _ _ _ _,?_⟩
  rw [move_graph,move_intro]

example (s : A.Value) :
    (smallBox .flat A h).graph (introAt .flat A (boundedFactor .flat A.d h) s) ≫
      (commonIso .flat A h).hom =
        (commonBox .flat A h).graph (introAt .flat (coded .flat A h) (common .flat) (A.quoteTerm h s)) := by
  rw [← graph_promote,Category.assoc,common_promote,← Category.assoc,graph_eq,graph_promote]

end

section
open Context.StrictFlat Context.StrictFlat.World
variable (G D : World.{u}) (f : Arr D G) (A : Fam G.lock) (R : G.Factor A)

example : under (G := D.lock) (D := G.lock) (under f) = under f ∧
    under (G := G) (D := G.lock) G.unit = 𝟙 G.lock.obj :=
  ⟨under_twice f,under_key G⟩

example (x : (A.pull (under f)).Value) :
    bind f A x ≫ G.pop A = f ∧ under (bind f A x) ≫ (G.fresh A).val = x.val :=
  ⟨bind_pop f A x,bind_fresh f A x⟩

example (C : Fam (G.extend (G.boxTy A R))) (b : (C.pull (G.includeAt A R)).Value) :
    Context.substitute (D.recBox (A.pull (under f)) R (C.pull (G.change A R f))
      (G.branch A R C b f)) (D.includeAt (A.pull (under f)) R) = G.branch A R C b f ∧
    D.recBox (A.pull (under f)) R (C.pull (G.change A R f)) (G.branch A R C b f) =
      Context.substitute (G.recBox A R C b) (G.change A R f) :=
  ⟨recBox_beta _ _ _ _ _, G.recBox_pull A R C b f⟩

end

section
open Context.StrictFlat Context.StrictFlat.World
variable (G : World.{u+1}) (A : Fam G.lock) (h : A.d.Bounded) (R : G.Factor A)

example (C : Fam (G.scope (G.lock.boxTy A R))) (v : (C.pull (G.includeLocked A R)).Value) :
    G.body A _ (G.abstraction A _ v) =
      Context.substitute (G.recLocked A R C v) (G.includeLocked A R) := by
  rw [beta,recLocked_beta]

example :
    (G.scopeIso A h).inv ≫ G.includeAt A (Context.Locked.boundedFactor .flat A.d h) ≫
      (G.boxIso A h).hom = G.includeAt (code A h) (Context.Locked.Transport.common .flat) := by
  rw [scopeIso_include, Iso.inv_hom_id_assoc]

end

section
open RSTT.ModalSTT Context.StrictFlat Context.StrictFlat.World
variable {th : ModalTheory} {ρ : Nat → Value.{u}} (h : Models th ρ)
    {g a x : ModalSTT.Raw}

include h in
example (hg : Derives th (.c g)) (ha : Derives th (.t g.lock a)) (hx : Derives th (.m g.lock a x)) :
    eval ρ (ModalSTT.Raw.compose g (g.ann a) (g.ext (g.box a))
      (ModalSTT.Raw.bind g g g.id a x) (g.includeAt a)) =
      eval ρ (g.graph (g.box a) (g.introBox a x)) :=
  (sound h (Derives.boxAt hg ha hx)).equal

include h in
example {j : ModalSTT.Fact ModalSTT.Raw} (d : Derives th j) : Holds (j.map (eval ρ)) :=
  sound h d

end

section
open RSTT.ModalSTT Context.StrictFlat Context.StrictFlat.World

example {th ψ : ModalTheory} {ρ : Nat → Value.{u}} {σ : Nat → ModalSTT.Raw}
    (s : Interprets th ψ σ) (h : Models ψ ρ) {j : ModalSTT.Fact ModalSTT.Raw}
    (d : Derives th j) : Holds (j.map (eval (eval ρ ∘ σ))) :=
  sound (Context.StrictFlat.World.restrict s h) d

example (X : Cubes.{u}) [IsFibrant X] {g a : ModalSTT.Raw} {ρ : Nat → Value.{u}}
    (hg : eval ρ g = .c empty) (ha : eval ρ a = .t empty.lock (Context.StrictFlat.World.Closed.parameter X)) :
    ∃ t : (empty.motive (Context.StrictFlat.World.Closed.parameter X)).Value,
      eval ρ (g.extract a) = .m (empty.extend (Context.StrictFlat.World.Closed.box X)) _ t ∧
      (Flat.Invertible t.val ↔ Flat.Invertible (Flat.constant X)) :=
  ⟨_,eval_extract _ _ hg ha,Context.StrictFlat.World.Closed.axiom5 X⟩

end

section
open Context Context.StrictFlat Context.StrictFlat.World
variable {X : Cubes.{u+1}} {g : FlatParameters.Env} {K : Scope.Frame g X}
  (B : Context.Family ((ModeAction.lock .flat).obj X)) (b : B.d.Bounded)
  {t a : TT.Expr} {z : (Locked.smallBox .flat B b).Value}
  {ρ : Nat → Value.{u+1}} {γ α : ModalSTT.Raw}

example (hz : Russell.Elab (.tm K t (.one .flat a) (Locked.smallBox .flat B b) z))
    (hg : eval ρ γ = .c (live X)) (ha : eval ρ α = .t (live X).lock B) :
    FlatParameters.Judges g (.one .out t) a ∧
    ∃ (v : (Locked.unlocked B).Value)
      (i : (Locked.smallBox .flat B b).total ⟶ (Bridge.target (live X) B).total)
      (s : ((live X).motive B).Value),
      WeakEquivalence i ∧
      eval ρ (γ.extract α) = .m ((live X).extend (Bridge.target (live X) B)) _ s ∧
      v.val = (Locked.smallBox .flat B b).graph z ≫ i ≫ s.val ∧
      Nonempty ((Locked.unlocked B).identity (Locked.out B b z) v).Value := by
  obtain ⟨ht,i,s,v,w,e,k,p⟩ := Bridge.live_joint B b hz hg ha
  exact ⟨ht.forget,v,i,s,w,e,k,p⟩

end

section
open Context.StrictFlat.World
variable {X Y : Cubes.{u}} [IsFibrant X] [IsFibrant Y] (f : X ⟶ Y)

example :
    Holds ((ModalSTT.Fact.m (.ext .empty (.box .empty Closed.source))
      (.afterBox .empty Closed.source Closed.target) Closed.test).map (eval (Closed.assign f))) :=
  sound (Closed.models f) Closed.typed

example : Closed.counitTest X ↔ Flat.Invertible (Flat.constant X) := Closed.passes5

example : Flat.Invertible f ↔ ∀ n, Closed.iterated f n := Closed.internal_iff f

example (R : Resolution X) (n : ℕ) : Closed.simplexTest R n := Closed.axiom7 R n

example {B : Cubes.{u+1}} [IsFibrant B] (D : Context.Family B) (h : Closed.covers D)
    {Z : Cubes.{u+1}} (i : Z ⟶ B) [Mono i] (z : (D.pull i).Value) :
    ∃ x : D.Value, Context.substitute x i = z :=
  Closed.extend D h i z

end

section
open Context.StrictFlat.World
variable {B : Cubes.{u+1}} [IsFibrant B] (D : Context.Family B)

example (m : Closed.Mere D) (h : Closed.CubicalLifts D.projection)
    {Z : Cubes.{u+1}} (i : Z ⟶ B) [Mono i] (z : (D.pull i).Value) :
    ∃ x : D.Value, Context.substitute x i = z :=
  Closed.extend D ((Closed.raw_tests_iff D m).mpr h) i z

example (m : Closed.Mere D) :
    Nonempty D.Value ↔ Closed.CubicalLifts D.projection :=
  Closed.section_iff D m

end

section
open Context Context.StrictFlat
variable (X : Cubes.{u+1}) [IsFibrant X]

example (z : (Unary.site X).Value) :
    ((Unary.site X).app _ (Unary.validFn X) z).val =
      (Unary.site X).graph z ≫ (Unary.lawName X).val :=
  Unary.valid_beta X z

example : ((Unary.site X).pi (decode (Unary.lawName X))).Value :=
  Unary.uniform X

example {Y : Cubes.{u+1}} (j : Y ⟶ (Unary.site X).total) [Mono j]
    (a : ((Unary.family X).pull j).Value) :
    ∃ t : ((Unary.site X).pi (Unary.family X)).Value,
      substitute ((Unary.site X).body _ t) j = a :=
  Unary.relative X j a

end

section
open Context Context.StrictFlat Context.A2
variable {X Y : Cubes.{u+1}}

example (p : Y ⟶ X) (z : (Unary.site X).Value) :
    (Unary.atInput (Unary.along z p)).val = p ≫ (Unary.atInput z).val :=
  Unary.apply_along z p

example (f : (Phoa.fn X).Value) (i : X ⟶ interval) (a : (SimplicialUniverse.type X).Value)
    (d : (SimplicialUniverse.decodeTerm a).Value) :
    let z := Unary.input f i a
    WeakEquivalence (Unary.image z) ∧
      ((Unary.W.pull (Unary.select z)).app _
        (Unary.asImage z (Unary.target f i a d))
        (Unary.proofArg f i a (Phoa.boundAt f i))).val = d.val :=
  Unary.specialize f i a d (Phoa.boundAt f i)

end

section
open Context Context.StrictFlat Context.StrictFlat.World.Closed
variable {B : Cubes.{u}} [IsFibrant B] (D : Family B) (n : ℕ)

example (t : (testPoint n D).Value) :
    ∃ v : boxedLift n D, restrictLift n D v = t :=
  restrictLift_surjective n D t

example (h : Mere D) (t : onCubes D)
    {Y : Cubes.{u}} (j : Y ⟶ B) [Mono j] (a : (D.pull j).Value) :
    ∃ b : D.Value, substitute b j = a :=
  World.Closed.extend D ((coordinates_iff D h).mp t) j a

example (X : Cubes.{u+1}) :
    (testPoint n (Unary.family X)).Value := Unary.witnessAt X n

example (X : Cubes.{u+1}) [IsFibrant X] :
    ((Unary.site X).pi (Unary.family X)).Value := Unary.byDescent X

end

section
open Context A2
variable {X Y : Cubes.{u+1}} (p : Y ⟶ X) (n : ℕ)

example : Clipped.shape n Y = (Clipped.shape n X).pull p :=
  Clipped.shape_pull n p

example {g : FlatParameters.Env} (G : Scope.Frame g X) :
    FlatParameters.Judges g (FlatParameters.Probes.Clipped.shape n) (.univ 0) :=
  (Clipped.named_elab G n).forget

example [IsFibrant X] (R : Resolution X) :
    FlatParameters.Judges FlatParameters.Env.empty (FlatParameters.Probes.Clipped.shape n)
      (.univ 0) ∧ Clipped.codeTest R n := by
  obtain ⟨h,w⟩ := Clipped.joint R n
  exact ⟨h.forget,w⟩

example : Clipped.domain.{u} n ≅ Flat.simplex n :=
  Clipped.decodedIso n

end

end Client
end RSTT.Triangulated
