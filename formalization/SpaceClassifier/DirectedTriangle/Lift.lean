import DirectedTriangle.Shape

/-! Lift an arbitrary triangle of spaces with both short sides prescribed. -/
open CategoryTheory
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Triangle
open Transfer Transfer.Double Families Families.Universe
open Transfer.Reedy hiding decode
open Split hiding proj
open UniverseExtension Families.Covariant Transfer.Geometric Inverse
universe u v w r
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096


variable {Γ : Double.{u+1}} {X : Double.{u+1}}

abbrev edge (d : Hom intervalObject Full) (U : Hom Γ (W.{u} false)) :=
  (restrict d Spaces).comp U
abbrev short₁ (U : Hom Γ (W.{u} false)) := edge (bot false) U
abbrev short₂ (U : Hom Γ (W.{u} false)) := edge (side false) U
abbrev chord (U : Hom Γ (W.{u} false)) := edge diag U

namespace Fill

def clamp (Γ : Double) :
    Hom (prod (prod Γ intervalObject) intervalObject) (prod Γ Full) where
  app z := (z.1.1,⟨z.1.2,⟨fun i => min (z.1.2.fn i) (z.2.fn i), fun h =>
    min_le_min (z.1.2.mono h) (z.2.mono h)⟩,fun _ => min_le_left _ _,fun h => Bool.noConfusion h⟩)
  nat _ _ _ := rfl

theorem below (Γ : Double) :
    (clamp Γ).comp (pinAt _ 0) = base Γ (bot false) :=
  Hom.ext fun _ => Prod.ext rfl (Position.ext rfl
    (Transfer.Arrow.ext fun _ => min_eq_right (Fin.zero_le _)))

theorem beside (Γ : Double) :
    (clamp Γ).comp (Families.over (pinAt Γ 1) intervalObject) = base Γ (side false) :=
  Hom.ext fun _ => Prod.ext rfl (Position.ext rfl
    (Transfer.Arrow.ext fun _ => min_eq_right (Fin.le_last _)))

theorem retract (Γ : Double) :
    (clamp Γ).comp (coordinates false) = .id _ :=
  Hom.ext fun z => Prod.ext rfl (Position.ext rfl
    (Transfer.Arrow.ext fun i => min_eq_right (z.2.le i)))

abbrev pointedArrows := Double.power intervalObject Marked.{u}

def inputs (U : Hom Γ (W.{u} false)) (l : Hom Γ pointedArrows.{u})
    (h : (postAt intervalObject pointed).comp l = short₁ U) :
    Hom (prod Γ intervalObject) Action.initialData :=
  Sec.extend (curry ((uncurry U).comp (clamp Γ))) ⟨uncurry l,
    (congrArg uncurry h).trans ((congrArg (uncurry U).comp (below Γ).symm).trans
      (at_curry ((uncurry U).comp (clamp Γ)) 0).symm)⟩

theorem right (U : Hom Γ (W.{u} false)) (l r : Hom Γ pointedArrows.{u})
    (h : (postAt intervalObject pointed).comp l = short₁ U)
    (k : (postAt intervalObject pointed).comp r = short₂ U)
    (e : (atEnd _ 1).comp l = (atEnd _ 0).comp r) :
    Action.arrowsToInputs.comp r = (inputs U l h).comp (pinAt Γ 1) := by
  have q : (curry ((uncurry U).comp (clamp Γ))).comp (pinAt Γ 1) = short₂ U :=
    (curry_pre _ _).symm.trans
      ((congrArg curry (congrArg (uncurry U).comp (beside Γ))).trans (curry_uncurry (short₂ U)))
  exact Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at (k.trans q.symm) z) (Hom.at e.symm z))

theorem lift (U : Hom Γ (W.{u} false)) (l r : Hom Γ pointedArrows.{u})
    (h : (postAt intervalObject pointed).comp l = short₁ U)
    (k : (postAt intervalObject pointed).comp r = short₂ U)
    (e : (atEnd _ 1).comp l = (atEnd _ 0).comp r) :
    ∃ x : Hom (prod Γ Full) Marked.{u}, pointed.comp x = uncurry U ∧
      x.comp (base Γ (bot false)) = uncurry l ∧ x.comp (base Γ (side false)) = uncurry r := by
  have m : Mono (map (pinAt Γ 1)) := by
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro i
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro j
    apply (mono_iff_injective _).mpr
    exact fun _ _ q => congrArg Prod.fst q
  have p := Action.trivial.{u}
  rw [Triv,isReedyTrivialFibration_iff_rlp_monomorphisms] at p
  obtain ⟨y,τ,σ⟩ := (lifting _ _).mpr (p _ m) _ _ (right U l r h k e)
  refine ⟨(uncurry y).comp (coordinates false),?_,?_,congrArg uncurry τ⟩
  · have w := congrArg uncurry (congrArg (Sec.drop pointed Action.start).comp σ)
    exact (congrArg (fun d => Hom.comp d (coordinates false))
      (w.trans (uncurry_curry ((uncurry U).comp (clamp Γ))))).trans
        (congrArg (uncurry U).comp (retract Γ))
  · exact congrArg (Sec.var pointed Action.start).map.comp σ

theorem diagonal (U : Hom Γ (W.{u} false)) (l r : Hom Γ pointedArrows.{u})
    (h : (postAt intervalObject pointed).comp l = short₁ U)
    (k : (postAt intervalObject pointed).comp r = short₂ U)
    (e : (atEnd _ 1).comp l = (atEnd _ 0).comp r) :
    ∃ y : Hom Γ pointedArrows.{u}, (postAt intervalObject pointed).comp y = chord U ∧
      (atEnd _ 0).comp y = (atEnd _ 0).comp l ∧ (atEnd _ 1).comp y = (atEnd _ 1).comp r := by
  obtain ⟨x,t,m,n⟩ := lift U l r h k e
  refine ⟨curry (x.comp (base Γ diag)),?_,?_,?_⟩
  · exact (congrArg curry (congrArg (fun v => Hom.comp v (base Γ diag)) t)).trans
      (curry_uncurry (chord U))
  · exact (at_curry _ _).trans (congrArg (fun v => Hom.comp v (pinAt Γ 0)) m)
  · exact (at_curry _ _).trans (congrArg (fun v => Hom.comp v (pinAt Γ 1)) n)
end Fill

end
end RSTT.Simplicial.DirectedUniverse.Triangle
