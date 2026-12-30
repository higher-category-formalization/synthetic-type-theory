import DirectedInverse.Sweep
import DirectedInverse.Vertex

/-!
# Recovering the arrow family

The universal lift along max(t,s) defines a map to the weighted limit
associated to the transport function. Its initial and final restrictions
preserve the raw elements exactly. At horizontal degree zero this gives
an isomorphism, so the map is a levelwise weak equivalence.
-/
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Inverse
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Families.Covariant Transfer.Geometric
universe u v w r
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000


namespace Sweep
variable {m n : ℕ}

abbrev back := uncurry (inverse.comp Action.comparison.{u})
abbrev params := Families.over Action.comparison.{u} intervalObject

theorem back_eq : back.{u} = (line universal (read_over _)).comp params :=
  congrArg (fun d => Hom.comp d params) (uncurry_curry (line universal (read_over _)))

def fromStart : Hom (cut tick.{u}) A where
  app z := ⟨(z.val.val.1.1,z.val.val.2),by
    have h : z.val.val.1.2 = constAt 0 := z.property
    exact z.val.property.trans (congrArg (tests.inclusion.comp eval).app (Prod.ext rfl h))⟩
  nat _ _ _ := rfl

theorem fromStart_eq : beginAt.comp fromStart.{u} = incl tick :=
  Hom.ext fun z => Subtype.ext (Prod.ext (Prod.ext rfl z.property.symm) rfl)

def initialInput : Hom (cut tick.{u}) (total src) :=
  (Split.lift generic (tests.inclusion.comp src) Action.comparison).comp fromStart

def finalValue : Hom E.{u} (total tgt) :=
  Sec.extend (Action.comparison.comp baseArrow) ⟨raw.comp carry,
    (congrArg (fun d => Hom.comp d carry) (Sec.var generic tests.inclusion).lies).trans
      (congrArg tests.inclusion.comp carry_over)⟩

theorem values : universal.comp initialInput.{u} = finalValue.comp (incl tick) := by
  have c : (elt tgt).comp (finalValue.comp (incl tick.{u})) =
      raw.comp ((carry.comp beginAt).comp fromStart) :=
    congrArg (raw.comp carry).comp fromStart_eq.symm
  exact Hom.ext fun z => Subtype.ext (Prod.ext rfl
    (Hom.at (((congrArg (fun g => Hom.comp g fromStart) carry_zero.symm)).trans c.symm) z))

def enter := assemble tick.{u} finalValue initialInput values

def marked := (tag universal (read_over _)).comp enter.{u}

theorem marked_over : pointed.comp marked.{u} = back.comp (proj eval) :=
  (congrArg (fun d => Hom.comp d enter) (over universal (read_over _))).trans
    (congrArg (fun d => Hom.comp d (proj eval)) back_eq.symm)

def recover : Hom E.{u} (total back) :=
  Sec.extend (proj eval) ⟨raw.comp marked,
    (congrArg (fun d => Hom.comp d marked) (Sec.var generic tests.inclusion).lies).trans
      (congrArg tests.inclusion.comp marked_over)⟩

theorem recover_over : (proj back).comp recover.{u} = proj eval := rfl

def initialRegion : Hom A.{u} (cut tick) :=
  ⟨fun z => ⟨beginAt.app z,rfl⟩,fun _ _ _ => rfl⟩

theorem enter_at_zero : enter.comp beginAt.{u} =
    (first universal).comp (initialInput.comp initialRegion) := by
  apply Hom.ext
  intro k l z
  let x := beginAt.app z
  refine (first_eq (enter.app x) rfl).symm.trans ?_
  exact congrArg ((first universal).comp initialInput).app (Subtype.ext (E.id x))

theorem enter_at_one : enter.comp endAt.{u} = (last universal).comp (finalValue.comp endAt) :=
  Hom.ext fun z => (last_eq (enter.app (endAt.app z)) rfl).symm

theorem recover_zero : (elt back).comp (recover.comp beginAt.{u}) = elt Action.start := by
  change raw.comp ((tag universal (read_over _)).comp (enter.comp beginAt)) = _
  rw [enter_at_zero]
  exact congrArg (fun d => raw.comp (Hom.comp d (initialInput.comp initialRegion)))
    (tagged_first universal (read_over _))

theorem recover_one : (elt back).comp (recover.comp endAt.{u}) = elt Action.finish := by
  change raw.comp ((tag universal (read_over _)).comp (enter.comp endAt)) = _
  rw [enter_at_one]
  exact (congrArg (fun d => raw.comp (Hom.comp d (finalValue.comp endAt)))
    (tagged_last universal (read_over _))).trans (congrArg raw.comp carry_one)

theorem endpoints (t : Transfer.Arrow 0 1) : t = constAt 0 ∨ t = constAt 1 := by
  have h : t = constAt (t 0) := Transfer.Arrow.ext (fun i =>
    congrArg t.fn ((show ∀ j : Fin 1, j = 0 by decide) i))
  rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) (t 0) with e|e
  · exact .inl (h.trans (congrArg constAt e))
  · exact .inr (h.trans (congrArg constAt e))

theorem same (z : E.{u}.level 0 n) : (recover.app z).val = z.val := by
  obtain ⟨⟨⟨x,t⟩,y⟩,h⟩ := z
  refine Prod.ext rfl ?_
  rcases endpoints t with rfl|rfl
  · exact Hom.at recover_zero ⟨(x,y),h⟩
  · exact Hom.at recover_one ⟨(x,y),h⟩

theorem back_zero : back.comp (pinAt Action.arrows.{u} 0) = Action.start :=
  congrArg (fun d => Hom.comp d Action.comparison) inverse_start

theorem back_one : back.comp (pinAt Action.arrows.{u} 1) = Action.finish :=
  congrArg (fun d => Hom.comp d Action.comparison) inverse_finish

theorem vertices (n : ℕ) : Function.Bijective (fun z : E.{u}.level 0 n => recover.app z) := by
  constructor
  · intro x y e
    exact Subtype.ext ((same x).symm.trans ((congrArg Subtype.val e).trans (same y)))
  · rintro ⟨⟨⟨x,t⟩,y⟩,h⟩
    have t0 : back.app (x,t) = eval.app (x,t) := by
      rcases endpoints t with rfl|rfl
      · exact Hom.at back_zero x
      · exact Hom.at back_one x
    let z : E.{u}.level 0 n :=
      ⟨((x,t),y),h.trans (congrArg tests.inclusion.app t0)⟩
    exact ⟨z,Subtype.ext (same z)⟩

theorem weak : Levelwise recover.{u} :=
  vertex_weak (pass eval) (pass back) recover_over vertices

end Sweep

end
end RSTT.Simplicial.DirectedUniverse.Inverse
