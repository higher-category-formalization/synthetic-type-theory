import OrdinarySlice.Comparison

/-!
# Ordinary Yoneda evaluation in the cylinder model

A natural transformation of ordinary set-valued functors is a section
over the strict based object. Precomposition with the comparison gives
the corresponding section over any presentation. Its evaluation at the
identity is the same ordinary element.
-/
namespace RSTT.Simplicial.Split.Parameter.OrdinarySlice
open Transfer Double Geometric Families Families.Covariant
open ArrowColumns (Presentation)
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
set_option maxRecDepth 4096

universe v w
variable {X A B : Double.{u}} {E : Double.{v}} {a : Hom terminal X}
    {f : Hom A X} {g : Hom B X} {i : Hom terminal A} {j : Hom terminal B}
    {p : Hom E X}
    (P : Presentation a f i) (Q : Presentation a g j)

def reindex : Sec p g ≃ Sec p f where
  toFun s := ⟨s.map.comp (mediate P Q),
    (congrArg (fun k => Hom.comp k (mediate P Q)) s.lies).trans (triangle P Q)⟩
  invFun s := ⟨s.map.comp (mediate Q P),
    (congrArg (fun k => Hom.comp k (mediate Q P)) s.lies).trans (triangle Q P)⟩
  left_inv s := Sec.ext (congrArg s.map.comp (retract Q P))
  right_inv s := Sec.ext (congrArg s.map.comp (retract P Q))

def value (s : Sec p f) : Sec p a :=
  ⟨s.map.comp i,(congrArg (fun k => Hom.comp k i) s.lies).trans
    ((P.target i).symm.trans
      (congrArg (fun l => Pasting.tgt l) P.unit))⟩

theorem value_reindex (s : Sec p g) :
    value P (reindex P Q s) = value Q s :=
  Sec.ext (congrArg s.map.comp (unit P Q))

variable {b : Hom Families.one X} (R : Presentation (global b) f i)

theorem value_strict (s : Sec p (Based.π b)) :
    value R (reindex R (standard b) s) =
      (Families.Covariant.Yoneda.evaluate s).pull (Families.unique terminal) :=
  value_reindex R (standard b) s

namespace Ordinary
open Transfer.NerveYoneda NerveYoneda.Family
open Families.LiftComparison Families.LiftComparison.Representable
open Transfer.YonedaComparison.OnNerves

variable {C : Cat.{u,v}} {d : C.Obj} {F : NerveYoneda.Family.{u,v,w} C}
    {A : Double.{max u v}} {f : Hom A C.object} {i : Hom terminal A}
    (S : Presentation (global (pointAt d)) f i)

def transformations (d : C.Obj) (F : NerveYoneda.Family.{u,v,w} C) :
    NatMap (represent d) F ≃ OrdinaryYoneda.Sections d F :=
  ⟨OrdinaryYoneda.encode,OrdinaryYoneda.decode,Diagram.decode_encode,
    OrdinaryYoneda.encode_decode⟩

def sections : NatMap (represent d) F ≃ Sec F.π f :=
  (transformations d F).trans (reindex S (standard (pointAt d)))

theorem evaluates (t : NatMap (represent d) F) :
    value S (sections S t) =
      atElement (F := F) terminal (NerveYoneda.Yoneda.evaluation t) := by
  have p := value_strict S (OrdinaryYoneda.encode t)
  rw [Diagram.evaluation] at p
  exact p

theorem evaluates_any (s : Sec F.π f) :
    value S s =
      atElement (F := F) terminal (NerveYoneda.Yoneda.evaluation ((sections S).symm s)) := by
  have p := evaluates S ((sections S).symm s)
  rw [Equiv.apply_symm_apply] at p
  exact p

end Ordinary
end
end RSTT.Simplicial.Split.Parameter.OrdinarySlice
