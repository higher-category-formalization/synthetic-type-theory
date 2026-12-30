import FamilyTransfer.LiftsComparison.Representable

/-!
# Transferring the two inverse laws to ordinary categories

The left source is a section over the actual based arrow object. The
right source is an ordinary natural transformation. Both operations are
compared before using either inverse law.
-/
namespace RSTT.Simplicial.Families.LiftComparison
open Transfer Transfer.Double Transfer.Geometric Transfer.NerveYoneda Covariant
universe a e w u v r s

variable {A : Double.{a}} {E : Double.{e}} {W : Double.{w}}
  {p : Hom E A} {x y : Hom W A} {f : Directed x y} {u : Sec p x}

namespace OrdinaryYoneda
open Representable Family
variable {C : Cat.{u,v}} {j : C.Obj} {F : Family.{u,v,r} C}

abbrev Sections (j : C.Obj) (F : Family C) := Sec F.π (Based.π (pointAt j))

def encode (g : NatMap (represent j) F) : Sections j F := seq (toElements j) (realize g)

def decode (s : Sections j F) : NatMap (represent j) F := Family.read (seq (fromElements j) s)

theorem decode_encode (g : NatMap (represent j) F) : decode (encode g) = g :=
  (congrArg Family.read (show seq (fromElements j) (encode g) = realize g from
    Sec.ext (congrArg (realize g).map.comp (Representable.right j)))).trans (read_realize _)

theorem encode_decode (s : Sections j F) : encode (decode s) = s := by
  unfold encode decode
  rw [realize_read]
  exact Sec.ext (congrArg s.map.comp (Representable.left j))

theorem evaluation (g : NatMap (represent j) F) :
    Covariant.Yoneda.evaluate (encode g) =
      atElement (F := F) one (NerveYoneda.Yoneda.evaluation g) :=
  Sec.ext (congrArg (realize g).map.comp (Representable.target j))

/-- Restriction of the abstract extension to the explicit coslice cone. -/
theorem onCone (a : Sec F.π (pointAt j)) :
    seq (fromElements j) (Covariant.Yoneda.extend (Elements.witness F) a) =
      NerveYoneda.Yoneda.extend a := by
  let s := Elements.witness F
  let l := s.lift (Based.universal (pointAt j)) (a.pull (unique _))
  let k := (cone j).run
  let u := a.map.comp (unique (represent j).total)
  have h : F.π.comp u = k.comp (pinAt _ 0) := (coneBase j).seed a
  have e : l.run.comp (over (fromElements j).map intervalObject) =
      F.starts.lift _ k u h := by
    apply StartLift.unique
    · exact (congrArg (fun q => Hom.comp q (over (fromElements j).map intervalObject))
        l.lies).trans (congrArg Directed.run (Based.read_classify (a := pointAt j) (cone j)))
    · exact congrArg (fun q => Hom.comp q (fromElements j).map) l.starts
  exact Sec.ext (congrArg (fun q => Hom.comp q (pinAt _ 1)) e)

theorem inverse (a : F.obj j) :
    encode (NerveYoneda.Yoneda.inverse (F := F) a) =
      Covariant.Yoneda.extend (Elements.witness F) (atElement (F := F) one a) := by
  unfold encode
  rw [NerveYoneda.Yoneda.realized_inverse, ← onCone]
  have round (s : Sections j F) : seq (toElements j) (seq (fromElements j) s) = s :=
    Sec.ext (congrArg s.map.comp (Representable.left j))
  exact round _

/-- Both ordinary inverse laws follow from the geometric ones. -/
theorem evaluation_inverse (a : F.obj j) :
    NerveYoneda.Yoneda.evaluation (NerveYoneda.Yoneda.inverse (F := F) a) = a := by
  apply NerveYoneda.Yoneda.atElement_inj (F := F)
  rw [← evaluation, inverse, Covariant.Yoneda.evaluate_extend]

theorem inverse_evaluation (g : NatMap (represent j) F) :
    NerveYoneda.Yoneda.inverse (F := F) (NerveYoneda.Yoneda.evaluation g) = g := by
  have h : encode (NerveYoneda.Yoneda.inverse (F := F) (NerveYoneda.Yoneda.evaluation g)) =
      encode g := by
    rw [inverse, ← evaluation, Covariant.Yoneda.extend_evaluate]
  exact (decode_encode _).symm.trans ((congrArg decode h).trans (decode_encode g))

end OrdinaryYoneda
end RSTT.Simplicial.Families.LiftComparison
