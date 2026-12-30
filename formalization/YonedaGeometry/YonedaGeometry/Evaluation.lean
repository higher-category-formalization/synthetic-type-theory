import YonedaGeometry.Identity

/-! The evaluation in the vertical slice is the reading of evid.
No hypothesis comparing two evaluation maps is supplied by the caller. -/
namespace RSTT.Simplicial.Split.External
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
set_option maxRecDepth 4096

namespace Lines
open Segal.Yoneda
variable (I : Input.{u}) (a : Hom terminal I.X) {W : Double.{u}}

abbrev S := (Lines.maps I a).total
abbrev sections := Probe.sections (T I) (arrows I a) (D I a)
abbrev constantAt (W : Double.{u}) :=
  Families.pair (.id W) ((unit I a).comp (Split.forget W))

def evaluate : Sec I.p (a.comp (Lines.maps I a).projection) := by
  let z := (sections I a _ (.id _)).pull (constantAt I a _)
  exact ⟨z.map,z.lies.trans (congrArg a.comp
    (Free.intoTerminal (Split.forget _) (Lines.maps I a).projection))⟩

def ev : Hom (S I a) (Sec.context I.p a) :=
  Sec.extend (Lines.maps I a).projection (evaluate I a)

theorem evalAt (b : Hom W (S I a)) :
    (Sec.var I.p a).map.comp ((ev I a).comp b) =
      (sections I a W b).map.comp (constantAt I a W) := by
  have q := Probe.sections_pull (T I) (arrows I a) (D I a) (.id _) b
  exact congrArg (fun s => (Sec.map s).comp (constantAt I a W)) q.symm

variable (h : IsReedyLeftFibration (map I.p))

theorem readsBody :
    Eval (@I.model.table) ((I.atPoint h a).extend (Lines.maps I a))
      (Segal.Yoneda.atId (.var 1) (.var 0))
      (((I.atMap a).pull (Lines.maps I a).projection).elem (evaluate I a)) := by
  let e := (I.atPoint h a).extend (Lines.maps I a)
  let g := Split.forget (S I a)
  have j : Eval (@I.model.table) e (.var 0)
      (((Lines.maps I a).pull g).elem (Probe.points _ _ (.id _))) := .var _ 0
  have v : Eval (@I.model.table) e (.var 1)
      (((T I).pull g).elem (Probe.arg (T I) (arg I a) _)) := by
    have k := congrArg (fun u => Eval (@I.model.table) e (.var 1)
      (((T I).pull u).elem ((arg I a).pull u)))
      (Free.intoTerminal (Lines.maps I a).projection g)
    exact Eq.mp k (.var _ 1)
  have r := Probe.twiceAt (T I) (arrows I a) (D I a) (arg I a) (idArg I a) (.id _)
    j v (readId I a WF.nil g v)
  have k := congrArg (fun i => Eval (@I.model.table) e (Segal.Yoneda.atId (.var 1) (.var 0))
    (Tagged.Elem.mk (D I a).tag ((sections I a (S I a) (.id _)).map.comp
      (Families.pair (.id _) (i.comp g))))) (point_eq I a)
  exact Eq.mp k r

theorem reads :
    Eval (@I.model.table) (I.atPoint h a) (evid (.var 0))
      ((Meaning.arr (Lines.maps I a) (I.atMap a)).elem (lam (evaluate I a))) :=
  .lam (T := Lines.maps I a) (Z := (I.atMap a).pull (Lines.maps I a).projection)
    (s := evaluate I a) (readsBody I a h)

include h in
theorem equivalence : Levelwise (ev I a) := by
  let Y := I.atMap a
  let T := Lines.maps I a
  let s : (Meaning.arr T Y).Value := lam (evaluate I a)
  have v := Meaning.weak (M := I.model) (s := s)
    (I.atPointLegal h a) (evaluation Input.pv.family Input.v)
    (Input.pv.family.instantiate Input.v.regular.ctx Input.v)
    (mapsName I a h) (I.atPointName h a) (reads I a h)
    (Proof.both I.model Input.pv Input.v none).1
  have e : Meaning.body T Y s = evaluate I a :=
    piBeta (p := T.d.p) (a := T.name) (evaluate I a)
  rw [e] at v
  exact v

end Lines

end
end RSTT.Simplicial.Split.External
