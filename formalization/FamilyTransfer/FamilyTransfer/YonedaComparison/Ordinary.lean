import FamilyTransfer.YonedaComparison.Comparison

/-!
# Ordinary Yoneda via the checked programs

Use only the comparison of operations with ordinary natural
transformations and injectivity. Neither ordinary inverse law nor
the corresponding preassembled law for the geometry is used.
-/
namespace RSTT.Simplicial.Transfer.YonedaComparison
open Families Families.Covariant Double Geometric
namespace OnNerves
open Program NerveYoneda Family Families.LiftComparison Families.LiftComparison.Representable
open Families.LiftComparison.OrdinaryYoneda (encode decode)

universe u v r
variable {C : Cat.{u,v}} {i : C.Obj} {F : Family.{u,v,r} C}

def element (F : Family C) {i : C.Obj} (a : F.obj i) :
    Role.value.meaning F.π (pointAt i) :=
  ULift.up (atElement (F := F) Families.one a)

theorem evaluation (n : Nat) (k : Role) (z : k.meaning F.π (pointAt i))
    (g : NatMap (represent i) F) :
    (ev n k).run F.π (pointAt i) (args (pointAt i) (Elements.witness F) k z) (encode g) =
      element F (NerveYoneda.Yoneda.evaluation g) :=
  congrArg ULift.up ((ev_run n (Elements.witness F) k z (encode g)).trans
    (Diagram.evaluation g))

theorem inverse (n : Nat) (k : Role) (z : k.meaning F.π (pointAt i)) (a : F.obj i) :
    (yon n k).run F.π (pointAt i) (args (pointAt i) (Elements.witness F) k z) (element F a) =
      encode (NerveYoneda.Yoneda.inverse (F := F) a) :=
  (yon_run n (Elements.witness F) k z (atElement (F := F) Families.one a)).trans
    (Diagram.inverse a).symm

theorem compute_compare (n : Nat) (a : F.obj i) :
    (compute n).run F.π (pointAt i) (args (pointAt i) (Elements.witness F) .value (element F a)) =
      element F (NerveYoneda.Yoneda.evaluation (NerveYoneda.Yoneda.inverse (F := F) a)) :=
  (congrArg ((ev n .value).run F.π (pointAt i)
    (args (pointAt i) (Elements.witness F) .value (element F a)))
    (inverse n .value (element F a) a)).trans (evaluation n .value (element F a) _)

theorem recover_compare (n : Nat) (g : NatMap (represent i) F) :
    (recover n).run F.π (pointAt i) (args (pointAt i) (Elements.witness F) .maps (encode g)) =
      encode (NerveYoneda.Yoneda.inverse (F := F) (NerveYoneda.Yoneda.evaluation g)) :=
  (congrArg ((yon n .maps).run F.π (pointAt i)
    (args (pointAt i) (Elements.witness F) .maps (encode g)))
    (evaluation n .maps (encode g) g)).trans (inverse n .maps (encode g) _)

theorem evaluation_inverse (a : F.obj i) :
    NerveYoneda.Yoneda.evaluation (NerveYoneda.Yoneda.inverse (F := F) a) = a := by
  apply NerveYoneda.Yoneda.atElement_inj (F := F)
  exact (congrArg ULift.down (compute_compare 0 a)).symm.trans
    (compute_run 0 (Elements.witness F) (atElement (F := F) Families.one a))

theorem inverse_evaluation (g : NatMap (represent i) F) :
    NerveYoneda.Yoneda.inverse (F := F) (NerveYoneda.Yoneda.evaluation g) = g :=
  let h := (recover_compare 0 g).symm.trans (recover_run 0 (Elements.witness F) (encode g))
  (Diagram.decode_encode _).symm.trans ((congrArg decode h).trans (Diagram.decode_encode g))

/-- Uniqueness can be checked on the identity arrow. -/
theorem ext {g h : NatMap (represent i) F}
    (e : g.app i (Between.id i) = h.app i (Between.id i)) : g = h :=
  (inverse_evaluation g).symm.trans
    ((congrArg (NerveYoneda.Yoneda.inverse (F := F) (x := i)) e).trans (inverse_evaluation h))

/-- An ordinary application of the transferred laws. -/
theorem exists_unique (a : F.obj i) :
    ∃ g : NatMap (represent i) F, g.app i (Between.id i) = a ∧
      ∀ h : NatMap (represent i) F, h.app i (Between.id i) = a → h = g :=
  ⟨NerveYoneda.Yoneda.inverse (F := F) a, evaluation_inverse a,
    fun _ e => ext (e.trans (evaluation_inverse (F := F) a).symm)⟩

end OnNerves
end RSTT.Simplicial.Transfer.YonedaComparison
