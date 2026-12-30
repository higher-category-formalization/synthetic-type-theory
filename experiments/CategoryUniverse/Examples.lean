import CategoryUniverse

/-! Cross-package clients. All universes are variable. -/
open CategoryTheory Limits MonoidalCategory Opposite HigherToposTheory
open scoped Simplicial TinyInterval.Derived
open RSTT.CategoryUniverse RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.DirectedUniverse.Modal.Resolved
open World World.Categories RSTT.Simplicial.Split RSTT.Simplicial.Split.Parameter
open RSTT.Grothendieck.HornLifts
open RSTT.Grothendieck.Straightening (Cocart FunCat unstraightenFunctor straightenFunctor)
open RSTT.FlatCriterion.Internal
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000

example (a b : Val category.{u}) :
    Nonempty (equivalent (carrier (Interval.source_fib a b)) (carrier (Interval.target_fib a b))
      (act _ _ (Interval.dua a b))).Value :=
  Interval.directed a b

example (a b : Val category.{u}) (f : flatFunctions a b _⦋0⦌) :
    catInfinity.edgeToFunctor (Interval.edge a b f) = Interval.functorOf a b f :=
  Interval.beta a b f

example {T : Double.{u+1}} (f : Hom T codes.{u}) (e : Δ[1] ⟶ Elements.sum f) :
    LocalEdge (Elements.drop f) e ↔ LocalEdge (familyOf (Elements.code f)).projection
      (e ≫ (Elements.comparison f).hom) := Elements.local_test f e

example {T : Double.{u+1}} (f g : Hom T codes.{u}) :
    Nonempty (Presents (Elements.drop f) (Elements.code g)) ↔
      AreHomotopic (Elements.code f) (Elements.code g) := Elements.recover f g

example (B : SSet.{u}) :
    AreHomotopic (unstraightenFunctor B ≫ straightenFunctor B) (𝟙 (FunCat B)) ∧
    AreHomotopic (straightenFunctor B ≫ unstraightenFunctor B) (𝟙 (Cocart B)) :=
  RSTT.Grothendieck.Straightening.straightening_equivalence B

example (B : SSet.{u}) (x y : FunCat B _⦋0⦌) :
    simplicialGeometricWeakEquivalences (Mapping.rectifyHom B x y) :=
  Mapping.rectifyHom_weak B x y

example (B : SSet.{u}) :
    SimplicialMap.IsCategoricalEquivalence (Intrinsic.unstraighten B) :=
  Intrinsic.equivalence B

example (B : SSet.{u}) (d : Hom (Diagrams.indexed B) codes.{u}) :
    ∃ f : MapOver
        (RSTT.Grothendieck.Straightening.lift.map (output (Diagrams.index B d)))
        (Diagrams.projection B d), SimplicialMap.IsCategoricalEquivalence f.hom :=
  Diagrams.total_comparison B d

example (B : SSet.{u}) :
    Nonempty (equivalent (carrier (Flat.fibrant (Diagrams.flat B)))
      (carrier (Diagrams.families_fib B)) (act _ _ (Diagrams.unstraighten B))).Value :=
  Diagrams.classification B

example {B X E : SSet.{u}} (p : E ⟶ B) [SSet.InnerFibration p] (f : X ⟶ B) :
    HomotopicalAlgebra.trivialFibrations _ (pullback.snd (TinyInterval.Derived.Selection.project p)
        (TinyInterval.Derived.Selection.base f)) ↔
      ∃ d : Hom (Diagrams.indexed X) Intrinsic.carrier.{u},
        Selection.codesFor (pullback.snd p f) (Intrinsic.classify.comp d) :=
  Intrinsic.tiny X p f

example {T : Double.{u+2}} (a : Hom T codes.{u}) :
    Nonempty (RSTT.Simplicial.Families.Sec Elements.project a) ↔
      Nonempty (RSTT.Simplicial.UniverseExtension.Codes.el
        (Encoding.family.comp (Encoding.substitute a))).Value :=
  (Encoding.sections a).nonempty_congr

example {W T : Double.{u+1}} (f : Hom T codes.{u}) (r : Hom W T) :
    Elements.along (Elements.substitute f r) ≫ (Elements.comparison f).hom =
      (Elements.comparison (f.comp r)).hom ≫ Elements.groth f r :=
  Elements.comparison_natural f r

example {X Y : SSet.{u}} (j : X ⟶ Y) :
    AreHomotopic (Diagrams.transfer Y ≫ RSTT.Grothendieck.Straightening.reindex j)
      (Diagrams.change (RSTT.Grothendieck.Straightening.lift.map j) ≫ Diagrams.transfer X) :=
  Diagrams.transfer_natural j

example (a : Val category.{u}) :
    ∃ k : Hom (Elements.decode (ReedyTotal.name (ReedyTotal.point a))).total
        (nerve (ReedyTotal.lifted a)),
      Nonempty (equivalent (carrier (ReedyTotal.closed (ReedyTotal.point a)))
        (carrier (terminalFib (ReedyTotal.lifted a))) (act _ _ k)).Value :=
  ReedyTotal.decodes a

example {B : SSet.{u}} [B.Quasicategory]
    (F : RSTT.Grothendieck.Straightening.lift.obj B ⟶ catInfinity.{u}) :
    ∃ g : LeanFormalizations.CompleteSegalSpaces.coherentNerve.obj
      (RSTT.Grothendieck.Straightening.lift.obj (outputFamily F).total) ⟶ ReedyTotal.source F,
      g ≫ ReedyTotal.drop F = LeanFormalizations.CompleteSegalSpaces.coherentNerve.map
        (RSTT.Grothendieck.Straightening.lift.map (output F)) ∧ ReedyTotal.weak g :=
  ReedyTotal.output_comparison F

example {T : Double.{u+1}} (a : Hom T RSTT.Simplicial.UniverseExtension.Codes.U.{u}) :
    (∃! c : Elements.base (T:=T) ⟶ Sieve.accepted, c ≫ Sieve.includeCode = OrdinaryFamilies.input a) ↔
      IsCocartesianFibration (OrdinaryFamilies.projection a) :=
  OrdinaryFamilies.factor a

example {Z : SSet.{u+1}} (f g : Z ⟶ Sieve.accepted.{u}) :
    AreHomotopic (f ≫ SmallCodes.normalize) (g ≫ SmallCodes.normalize) ↔
      Nonempty (Presents (pullback.snd Sieve.bundle f) (g ≫ Sieve.classifier)) :=
  SmallCodes.same f g

noncomputable example {T : Double.{u+1}} (a : Hom T codes.{u}) :
    RSTT.Simplicial.Families.Sec Elements.project a ≃
      (RSTT.Simplicial.UniverseExtension.Codes.el (SmallCodes.forget.comp a)).Value :=
  SmallCodes.terms a

section
open LeanFormalizations.CompleteSegalSpaces
open RSTT.Simplicial.UniverseExtension RSTT.Simplicial.DirectedUniverse.Inverse
open OrdinaryFamilies
variable {T : Double.{u+1}} (a : Hom T Codes.U.{u})
    (h : IsCompleteSegalSpaceSpec (Reedy.obj T))
    (t : IsCompleteSegalSpaceSpec (Reedy.obj (domain a).total))

example : @admitted T a (inner a h t) ↔
    ∃ d : Hom T codes.{u}, Nonempty (Deformation a (SmallCodes.forget.comp d)) :=
  classified_iff a h t

include h t in
example (d : Hom T codes.{u}) :
    Nonempty (Deformation a (SmallCodes.forget.comp d)) ↔
      Nonempty (RSTT.Grothendieck.Straightening.Comparison (projection a) (Elements.code d)) :=
  comparison_iff a h t d

include h t in
example (d d' : Hom T codes.{u}) (w : Deformation a (SmallCodes.forget.comp d)) :
    Nonempty (Deformation a (SmallCodes.forget.comp d')) ↔
      AreHomotopic (Elements.code d) (Elements.code d') :=
  OrdinaryFamilies.unique a h t d d' w

example {A B : BisimplicialSet.{u}} (ha : IsCompleteSegalSpaceSpec A)
    (hb : IsCompleteSegalSpaceSpec B) (f : A ⟶ B) :
    ReedyTotal.weak f ↔ SSet.categoricalEquivalences (rowZero.map f) :=
  Detect.levelwise_iff ha hb f
end

open RSTT.Grothendieck.Straightening (markedPullback) in
example {X Y : SSet.{u}} (j : X ⟶ Y) :
    AreHomotopic (Diagrams.transfer Y ≫ markedPullback j)
      (Diagrams.change (RSTT.Grothendieck.Straightening.lift.map j) ≫ Diagrams.transfer X) :=
  Diagrams.marked_natural j

section
open LeanFormalizations.CompleteSegalSpaces
open RSTT.Simplicial.UniverseExtension RSTT.Simplicial.DirectedUniverse.Inverse
open OrdinaryFamilies
variable {T : Double.{u+1}} (a : Hom T Codes.U.{u})
    (h : IsCompleteSegalSpaceSpec (Reedy.obj T))

include h in
example : passes a ↔
    ∃ d : Hom T codes.{u}, Nonempty (Deformation a (SmallCodes.forget.comp d)) :=
  OrdinaryFamilies.criterion a h

include h in
example (d : Hom T codes.{u}) :
    Nonempty (Deformation a (SmallCodes.forget.comp d)) ↔
      passes a ∧ Nonempty (RSTT.Grothendieck.Straightening.Comparison (projection a) (Elements.code d)) :=
  OrdinaryFamilies.fixed a h d

include h in
example {W : Double.{u+1}} (k : IsCompleteSegalSpaceSpec (Reedy.obj W)) (r : Hom W T)
    (v : passes a) : passes (a.comp r) :=
  OrdinaryFamilies.stable a h k r v
end

section
open RSTT.Simplicial.DirectedUniverse
open World.CodesModel.Diagrams
variable {C : Double.{u+1}} (F G : Hom C Spaces.{u})

example : Nonempty (equivalent (carrier (SpaceTransfer.arrow F G))
    (carrier (SpaceTransfer.functions F G)) (act _ _ (components F G))).Value :=
  SpaceTransfer.natural F G

example (x : Hom RSTT.Simplicial.Split.terminal.{u+1} C) :
    Nonempty (equivalent (carrier (SpaceTransfer.maps F x))
      (carrier (SpaceTransfer.value F x)) (act _ _ (Yoneda.evaluate x F))).Value :=
  SpaceTransfer.yoneda F x

end

section
open RSTT.Simplicial.UniverseExtension
open RSTT.Simplicial.DirectedUniverse.Inverse
open LeanFormalizations.CompleteSegalSpaces
variable {T : Double.{u+1}} (a : Hom T Codes.U.{u})
    (h : IsCompleteSegalSpaceSpec (Reedy.obj T))

include h in
example : OrdinaryFamilies.passes a ↔
    ∃ k : Hom T Intrinsic.carrier.{u}, Nonempty (Deformation a (Intrinsic.ordinary.comp k)) :=
  Intrinsic.criterion a h

include h in
example (k l : Hom T Intrinsic.carrier.{u}) (e : Deformation a (Intrinsic.ordinary.comp k)) :
    Nonempty (Deformation a (Intrinsic.ordinary.comp l)) ↔
      AreHomotopic (Intrinsic.rowName k) (Intrinsic.rowName l) :=
  Intrinsic.determines a h k l e

end
