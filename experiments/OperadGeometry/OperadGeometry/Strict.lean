import OperadGeometry.Comparison
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.CoherentNerveRightMapping

/-!
# Fixed-base operation spaces in HCFP's strict right mapping spaces

Take right mapping spaces in the opposite coherent nerve used in Enriched.
Both endpoints and the base point are specified. The comparison is natural
for the actual map on right mapping spaces, and carries the fiber to the
Q-singular complex of the operation groupoid's nerve.
-/

namespace RSTT.OperadGeometry.Higher.Strict

open CategoryTheory Limits Opposite HigherToposTheory SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories (rightMappingSingular opEdgeMap)
open HigherToposTheory.NerveSimplices (edge)
open RSTT.FinLifts RSTT.Simplicial.Transfer.FinStar
open scoped _root_.Simplicial
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

abbrev Q : SSet.{0} ⥤ SSet.{0} := rightMappingSingular coherentRealizationObjectsIso

local instance : PreservesLimits Q :=
  coherentRightMappingAdjunction.rightAdjoint_preservesLimits

def point : (Δ[0] : SSet.{0}) ≅ Q.obj Δ[0] :=
  SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso
    (SSet.stdSimplex.isTerminalObj₀.isTerminalObj Q _)


/-! ## The comparison for a simplicial functor and a specified base point -/

namespace General

variable {C D : SmallSimplicialCategory.{0}} {a b : C}

abbrev N (C : SmallSimplicialCategory.{0}) := simplicialNerveFunctor.obj C

abbrev atObj {C : SmallSimplicialCategory.{0}} (a : C) : (N C).obj (op ⦋0⦌) :=
  (coherentNerveVertexEquiv C).symm a

def align {x y : (N C).obj (op ⦋0⦌)} (h : coherentNerveVertexEquiv C x = a)
    (k : coherentNerveVertexEquiv C y = b) :
    rightMappingSpace x y ≅ Q.obj (a ⟶[SSet.{0}] b) :=
  coherentNerveRightMappingIso x y ≪≫ Q.mapIso (eqToIso (by rw [h,k]))

def source (a b : C) :
    rightMappingSpace (atObj a) (atObj b) ≅ Q.obj (a ⟶[SSet.{0}] b) :=
  align ((coherentNerveVertexEquiv C).apply_symm_apply a)
    ((coherentNerveVertexEquiv C).apply_symm_apply b)

variable (F : C ⟶ D)

abbrev atImage (a : C) :=
  (simplicialNerveFunctor.map F).app (op ⦋0⦌) (atObj a)

theorem image (a : C) :
    coherentNerveVertexEquiv D (atImage F a) = F.obj a :=
  (coherentNerveVertexEquiv_naturality F (atObj a)).trans
    (congrArg F.obj ((coherentNerveVertexEquiv C).apply_symm_apply a))

def target (a b : C) :
    rightMappingSpace (atImage F a) (atImage F b) ≅ Q.obj (F.obj a ⟶[SSet.{0}] F.obj b) :=
  align (image F a) (image F b)

abbrev map (a b : C) :=
  rightMappingSpaceMap (simplicialNerveFunctor.map F) (atObj a) (atObj b)

theorem natural (a b : C) :
    map F a b ≫ (target F a b).hom = (source a b).hom ≫ Q.map (F.map a b) := by
  have h {x y : (N C).obj (op ⦋0⦌)} (e : coherentNerveVertexEquiv C x = a)
      (f : coherentNerveVertexEquiv C y = b)
      (e' : coherentNerveVertexEquiv D ((simplicialNerveFunctor.map F).app (op ⦋0⦌) x) = F.obj a)
      (f' : coherentNerveVertexEquiv D ((simplicialNerveFunctor.map F).app (op ⦋0⦌) y) = F.obj b) :
      rightMappingSpaceMap (simplicialNerveFunctor.map F) x y ≫ (align e' f').hom =
      (align e f).hom ≫ Q.map (F.map a b) := by
    subst a b
    unfold align
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, coherentNerveRightMappingIso_naturality]
    simp only [Q, CategoryTheory.Functor.mapIso_hom, eqToIso.hom, eqToHom_refl,
      CategoryTheory.Functor.map_id, Category.comp_id, Category.assoc,
      ← CategoryTheory.Functor.map_comp, LeanFormalizations.Quasicategories.RightMappingComparison.homMap,
      eqToHom_trans]
  exact h ((coherentNerveVertexEquiv C).apply_symm_apply a)
    ((coherentNerveVertexEquiv C).apply_symm_apply b) (image F a) (image F b)

def baseVertex (a b : C) (t : Δ[0] ⟶ (F.obj a ⟶[SSet.{0}] F.obj b)) :=
  SSet.yonedaEquiv (point.hom ≫ Q.map t ≫ (target F a b).inv)

theorem baseVertex_eq (a b : C) (t : Δ[0] ⟶ (F.obj a ⟶[SSet.{0}] F.obj b)) :
    (SSet.const (baseVertex F a b t) : Δ[0] ⟶ _) ≫ (target F a b).hom =
      point.hom ≫ Q.map t := by
  rw [← cancel_mono (target F a b).inv, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, Category.assoc]
  exact SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)

theorem strictPullback {V : SSet.{0}} (j : V ⟶ (a ⟶[SSet.{0}] b))
    (t : Δ[0] ⟶ (F.obj a ⟶[SSet.{0}] F.obj b))
    (h : IsPullback j (SSet.stdSimplex.isTerminalObj₀.from _) (F.map a b) t) :
    IsPullback (Q.map j ≫ (source a b).inv)
      (SSet.stdSimplex.isTerminalObj₀.from _) (map F a b) (SSet.const (baseVertex F a b t)) := by
  refine (h.map Q).of_iso' (Iso.refl _) (source a b) point (target F a b) ?_ ?_ ?_ ?_
  · simp
  · exact (SSet.stdSimplex.isTerminalObj₀.isTerminalObj Q _).hom_ext _ _
  · exact (natural F a b).symm
  · exact (baseVertex_eq F a b t).symm

open MonoidalCategory CartesianMonoidalCategory

def read {x y : (N C).obj (op ⦋0⦌)} (w : Δ[0] ⟶ rightMappingSpace x y) :=
  (rightMappingSpaceHomEquiv Δ[0] x y w).val

/-! ## Reading the comparison on actual edges

The thickened interval represents an enriched point. Its forward Hom is
terminal. Thus its right mapping space is terminal too. This identifies
the comparison on the generating edge. Naturality then suffices for every
edge, with no choice of a representative inside a homotopy class.
-/

private theorem represented (u : 𝟙_ SSet.{0} ⟶ (a ⟶[SSet.{0}] b)) :
    ∃ G : cosimplicialThickening.obj ⦋1⦌ ⟶ C,
      ∃ h : G.obj coherentIntervalSource = a, ∃ k : G.obj coherentIntervalTarget = b,
        u = coherentIntervalPathIso.hom ≫
          LeanFormalizations.Quasicategories.RightMappingComparison.homMap G h k := by
  let e := coherentNerveEdgeOfPoint u
  refine ⟨SSet.yonedaEquiv e.val, (coherentNerveEdge_source _).symm.trans e.property.1,
    (coherentNerveEdge_target _).symm.trans e.property.2, ?_⟩
  apply (SSet.unitHomEquiv _).injective
  exact ((coherentNerveEdgeEquiv_apply e).symm.trans
    ((coherentNerveEdgeEquiv _ _).apply_symm_apply _)).symm

private theorem interval
    (w : Δ[0] ⟶ rightMappingSpace (atObj coherentIntervalSource.{0}) (atObj coherentIntervalTarget)) :
    read w = (simplicialJoinStdIso 0 0).hom ≫
      (coherentNerveEdgeOfPoint coherentIntervalPathIso.hom).val := by
  let e := coherentNerveEdgeOfPoint coherentIntervalPathIso.{0}.hom
  have s := (coherentNerveVertexEquiv _).eq_symm_apply.mpr e.property.1
  have t := (coherentNerveVertexEquiv _).eq_symm_apply.mpr e.property.2
  change SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ e.val) = _ at s
  change SSet.yonedaEquiv (SSet.stdSimplex.δ 0 ≫ e.val) = _ at t
  rw [SSet.stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const] at s
  rw [SSet.stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const] at t
  have tr := ((isTerminalTensorUnit.ofIso coherentIntervalPathIso.{0}).isTerminalObj Q _).ofIso
    (source coherentIntervalSource coherentIntervalTarget).symm
  rw [tr.hom_ext w (SSet.const (rightMappingSpaceEdgeVertex e.val s t))]
  exact rightMappingSpaceHomEquiv_const_edgeVertex e.val s t

private theorem extended (G : cosimplicialThickening.{0}.obj ⦋1⦌ ⟶ C) :
    read (point.hom ≫ Q.map (toUnit Δ[0] ≫ coherentIntervalPathIso.hom ≫
      G.map coherentIntervalSource coherentIntervalTarget) ≫
        (target G coherentIntervalSource coherentIntervalTarget).inv) =
      (simplicialJoinStdIso 0 0).hom ≫ (coherentNerveEdgeOfPoint
        (coherentIntervalPathIso.hom ≫ G.map coherentIntervalSource coherentIntervalTarget)).val := by
  let i := coherentIntervalSource.{0}
  let j := coherentIntervalTarget.{0}
  let w := point.hom ≫ Q.map (toUnit Δ[0] ≫ coherentIntervalPathIso.hom) ≫ (source i j).inv
  have r : point.hom ≫ Q.map (toUnit Δ[0] ≫ coherentIntervalPathIso.hom ≫ G.map i j) ≫
      (target G i j).inv = w ≫ map G i j := by
    apply (cancel_mono (target G i j).hom).1
    unfold w
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc _ (map G i j), natural G, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc, ← CategoryTheory.Functor.map_comp, Category.assoc]
  rw [r, ← coherentNerveEdgeOfPoint_map]
  exact (rightMappingSpaceMap_homEquiv (simplicialNerveFunctor.map G) _ _ w).trans
    ((congrArg (fun a => a ≫ simplicialNerveFunctor.map G) (interval w)).trans (Category.assoc _ _ _))

theorem read_point {x y : (N C).obj (op ⦋0⦌)}
    (h : coherentNerveVertexEquiv C x = a) (k : coherentNerveVertexEquiv C y = b)
    (u : 𝟙_ SSet.{0} ⟶ (a ⟶[SSet.{0}] b)) :
    read (point.hom ≫ Q.map (toUnit Δ[0] ≫ u) ≫ (align h k).inv) =
      (simplicialJoinStdIso 0 0).hom ≫ (coherentNerveEdgeOfPoint u).val := by
  obtain ⟨G,r,s,e⟩ := represented u
  subst e r s
  have ex := (coherentNerveVertexEquiv C).injective (h.trans (image G _).symm)
  have ey := (coherentNerveVertexEquiv C).injective (k.trans (image G _).symm)
  subst x y
  simp only [LeanFormalizations.Quasicategories.RightMappingComparison.homMap, eqToHom_refl,
    Category.comp_id]
  exact extended G

theorem baseVertex_read (a b : C) (u : 𝟙_ SSet.{0} ⟶ (F.obj a ⟶[SSet.{0}] F.obj b)) :
    read (SSet.const (baseVertex F a b (toUnit Δ[0] ≫ u))) =
      (simplicialJoinStdIso 0 0).hom ≫ (coherentNerveEdgeOfPoint u).val := by
  rw [← SSet.yonedaEquiv_symm_zero, baseVertex, Equiv.symm_apply_apply]
  exact read_point (image F a) (image F b) u

end General

/-! ## Applying the comparison to the category of operators -/

variable {q : Prop} {A B : Type} [AddCommGroup A] [AddCommGroup B]
variable (B) (X Y : ListObj q A) (f : Based X.arity Y.arity)

abbrev arityPoint : Δ[0] ⟶
    ((projection q A B).obj (tag B Y) ⟶[SSet.{0}] (projection q A B).obj (tag B X)) :=
  SSet.const (Y := discrete (op (size Y) ⟶ op (size X))) (show size X ⟶ size Y from f).op

def vertex :=
  General.baseVertex (projection q A B) (tag B Y) (tag B X) (arityPoint B X Y f)

theorem vertex_read :
    General.read (SSet.const (vertex B X Y f)) =
      (simplicialJoinStdIso 0 0).hom ≫
      opEdgeMap (edge (show size X ⟶ size Y from f)) ≫ reversal.hom := by
  rw [reversal, Iso.trans_hom, ← Category.assoc (opEdgeMap _), Reversal.edge_op, discrete_edge]
  exact General.baseVertex_read (projection q A B) (tag B Y) (tag B X)
    (dpoint (D := ClassifyingDiagram.Pointed.Sizeᵒᵖ) (show size X ⟶ size Y from f).op)

abbrev fiber := rightMappingSpaceMapFiber (simplicialNerveFunctor.map (projection q A B))
  (General.atObj (tag B Y)) (General.atObj (tag B X)) (vertex B X Y f)

abbrev forget := pullback.fst (General.map (projection q A B) (tag B Y) (tag B X))
  (SSet.const (vertex B X Y f) : Δ[0] ⟶ _)

def identify : fiber B X Y f ≅ Q.obj (operations B X Y f) :=
  (General.strictPullback (projection q A B) (a := tag B Y) (b := tag B X)
    (incl B X Y f) (arityPoint B X Y f) (Higher.fiber B X Y f)).isoPullback.symm

theorem triangle :
    (identify B X Y f).hom ≫ Q.map (incl B X Y f) =
      forget B X Y f ≫ (General.source (tag B Y) (tag B X)).hom := by
  let i := General.source (tag B Y) (tag B X)
  have h := (General.strictPullback (projection q A B) (a := tag B Y) (b := tag B X)
    (incl B X Y f) (arityPoint B X Y f) (Higher.fiber B X Y f)).isoPullback_inv_fst
  apply (cancel_mono i.inv).1
  rw [Category.assoc, Category.assoc, i.hom_inv_id, Category.comp_id]
  exact h

/-- The mate of the Q-projection, natural on all enriched mapping complexes. -/
def send (K : SSet.{0}) : K ⟶ Q.obj K :=
  coherentRightMappingAdjunction.homEquiv K K (coherentRightMappingProjection.app K)

theorem send_natural {K L : SSet.{0}} (u : K ⟶ L) :
    send K ≫ Q.map u = u ≫ send L := by
  unfold send
  rw [← coherentRightMappingAdjunction.homEquiv_naturality_left,
    coherentRightMappingProjection.naturality]
  exact (coherentRightMappingAdjunction.homEquiv_naturality_right _ _).symm

theorem send_weak (K : SSet.{0}) [K.KanComplex] :
    simplicialGeometricWeakEquivalences (send K) := by

  let P := coherentRightMappingProjection.{0}
  let J := LeanFormalizations.Quasicategories.toKanHomotopyCategory.{0}
  have h : rightMappingRealization.map (send K) ≫ coherentRightMappingAdjunction.counit.app K =
      P.app K :=
    (coherentRightMappingAdjunction.homEquiv_counit K K (send K)).symm.trans
      (Equiv.symm_apply_apply _ _)
  have p (V : SSet.{0}) : IsIso (J.map (P.app V)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (coherentRightMappingProjection_geometricWeakEquivalence V)
  have : IsIso (J.map (coherentRightMappingAdjunction.counit.app K)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (coherentRightMappingCounit_geometricWeakEquivalence K)
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
  change IsIso (J.map (send K))
  have : IsIso (J.map (rightMappingRealization.map (send K))) := by
    apply (isIso_comp_right_iff _ (J.map (coherentRightMappingAdjunction.counit.app K))).1
    rw [← J.map_comp, h]
    exact p _
  have := p K
  have := p (Q.obj K)
  apply (isIso_comp_left_iff (J.map (P.app K)) _).1
  rw [← J.map_comp, ← show rightMappingRealization.map (send K) ≫ P.app _ = P.app K ≫ send K from
    P.naturality (send K), J.map_comp]
  infer_instance

/-- The actual map on strict right mapping spaces is a Kan fibration. -/
theorem projection_fibration : HomotopicalAlgebra.Fibration
    (General.map (projection q A B) (tag B Y) (tag B X)) :=
  let _ := (inner q A B).2.1
  let _ := (inner q A B).2.2
  fibration_rightMappingSpaceMap _ _ _

theorem homotopy : IsHomotopyCartesian (forget B X Y f)
    (pullback.snd _ _) (General.map (projection q A B) (tag B Y) (tag B X))
      (SSet.const (vertex B X Y f) : Δ[0] ⟶ _) :=
  let _ := projection_fibration B X Y
  isHomotopyCartesian_of_isPullback (IsPullback.of_hasPullback _ _)

theorem kan : (fiber B X Y f).KanComplex :=
  let _ := (inner q A B).2.1
  let _ := (inner q A B).2.2
  kanComplex_rightMappingSpaceMapFiber _ _ _ _

def includeOps : operations B X Y f ⟶ fiber B X Y f :=
  send _ ≫ (identify B X Y f).inv

theorem include_forget :
    includeOps B X Y f ≫ forget B X Y f =
      incl B X Y f ≫ send _ ≫ (General.source (tag B Y) (tag B X)).inv := by
  apply (cancel_mono (General.source (tag B Y) (tag B X)).hom).1
  unfold includeOps
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← triangle, Iso.inv_hom_id_assoc, send_natural]

/-- The geometric weak equivalence sends each operation to the nerve edge
giving the original lift after reversing the coherent nerve. -/
theorem include_read (u : Projections.Ops X Y f) :
    General.read (NerveSimplices.point (show Ops B X Y f from ⟨u⟩) ≫
      includeOps B X Y f ≫ forget B X Y f) =
      (simplicialJoinStdIso 0 0).hom ≫ (coherentNerveEdgeOfPoint (arrow B u.val)).val := by
  rw [include_forget, ← Category.assoc, ← Category.assoc, ← send_natural]
  have w : send (Δ[0] : SSet.{0}) = point.hom :=
    (SSet.stdSimplex.isTerminalObj₀.isTerminalObj Q _).hom_ext _ _
  rw [w, Category.assoc]
  exact General.read_point ((coherentNerveVertexEquiv _).apply_symm_apply (tag B Y))
    ((coherentNerveVertexEquiv _).apply_symm_apply (tag B X)) (arrow B u.val)

theorem weak : simplicialGeometricWeakEquivalences (includeOps B X Y f) := by
  have := operations_kan B X Y f
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ (send_weak _)
    (simplicialGeometricWeakEquivalences.of_isIso _)

theorem loop [Nontrivial B] (u : Projections.Ops X Y f) (j : Fin Y.arity) :
    ClassifyingDiagram.Higher.hasLoop (fiber B X Y f) := by
  have := operations_kan B X Y f
  have := kan B X Y f
  have h := (LeanFormalizations.Quasicategories.categoricalEquivalences_iff_kanComplex_and_isIso
    (includeOps B X Y f)).2 ⟨inferInstance,
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 (weak B X Y f)⟩
  let F := SSet.mapHomotopyCategory (includeOps B X Y f)
  have : F.IsEquivalence := SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences h
  obtain ⟨x,g,hg⟩ := operations_loop (B := B) u j
  exact ⟨F.obj x, F.map g, fun he => hg (F.map_injective (he.trans (F.map_id x).symm))⟩

variable (L : Projections Y)

abbrev part (i : Fin Y.arity) := fiber B X (L.target i) (f.seq (πmap i))

def project (i : Fin Y.arity) : fiber B X Y f ⟶ part B X Y f L i :=
  (identify B X Y f).hom ≫ Q.map (Higher.project B X L f i) ≫
    (identify B X (L.target i) (f.seq (πmap i))).inv

def decomposition : fiber B X Y f ≅ ∏ᶜ part B X Y f L :=
  identify B X Y f ≪≫ Q.mapIso (Higher.decomposition B X L f) ≪≫
    PreservesProduct.iso Q (Piece B X L f) ≪≫
      Pi.mapIso (fun i => (identify B X (L.target i) (f.seq (πmap i))).symm)

theorem decomposition_π (i : Fin Y.arity) :
    (decomposition B X Y f L).hom ≫ Pi.π (part B X Y f L) i = project B X Y f L i := by
  simp only [decomposition, project, Iso.trans_hom, Category.assoc, CategoryTheory.Functor.mapIso_hom,
    Pi.mapIso_hom_π, Iso.symm_hom, PreservesProduct.iso_hom, piComparison_comp_π_assoc,
    ← CategoryTheory.Functor.map_comp_assoc, Higher.decomposition_π]

/-- Each component acts by the chosen whiskering map, over the comparison
with the unrestricted right mapping complex. -/
theorem post (i : Fin Y.arity) :
    project B X Y f L i ≫ (identify B X (L.target i) (f.seq (πmap i))).hom ≫
      Q.map (incl B X (L.target i) (f.seq (πmap i))) =
    forget B X Y f ≫ (General.source (tag B Y) (tag B X)).hom ≫
      Q.map (eHomWhiskerRight SSet.{0}
        (ForgetEnrichment.homOf SSet.{0} (arrow B (L.leg i)))
        (ForgetEnrichment.of SSet.{0} (tag B X))) := by
  unfold project
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← CategoryTheory.Functor.map_comp, Higher.post, CategoryTheory.Functor.map_comp,
    ← Category.assoc, triangle, Category.assoc]

theorem include_project (i : Fin Y.arity) :
    includeOps B X Y f ≫ project B X Y f L i =
      Higher.project B X L f i ≫ includeOps B X (L.target i) (f.seq (πmap i)) := by
  unfold project includeOps
  rw [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, send_natural, Category.assoc]

end
end RSTT.OperadGeometry.Higher.Strict
