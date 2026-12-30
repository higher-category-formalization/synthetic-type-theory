import DependentTransfer.Pack

namespace RSTT.Simplicial.Split.External.DepTransfer
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
open Segal.Yoneda
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
set_option maxRecDepth 4096

namespace Curried

variable (I J : Input.{u}) (a : Hom terminal I.X)
  (h : IsReedyLeftFibration (map J.p))
variable (k : Hom (U I a).total J.X)

abbrev sections := Probe.sections (T I) (out I a) (Z I J a k)
abbrev S := (space I J a k).total
abbrev readPoint := Probe.point (T I) (out I a) (arg I a) (Lines.idArg I a)

theorem pack_point : (Pairs.close (T I) (out I a)).comp (readPoint I a) = center I a :=
  (congrArg (Pairs.close (T I) (out I a)).comp (show readPoint I a =
    (Pairs.expand (T I) (out I a)).comp (center I a) from rfl)).trans
    (congrArg (fun g => Hom.comp g (center I a)) (Pairs.close_open (T I) (out I a)))

abbrev pin (W : Double.{u}) := Probe.pin (T I) (out I a) (arg I a) (Lines.idArg I a) W

def evaluate : Sec J.p ((k.comp (center I a)).comp (space I J a k).projection) := by
  let z := (sections I J a k _ (.id _)).pull (pin I a _)
  refine ⟨z.map,z.lies.trans ?_⟩
  exact congrArg k.comp ((congrArg (fun g => Hom.comp g (Split.forget (S I J a k)))
    (pack_point I a)).trans (congrArg (center I a).comp (Free.intoTerminal _ _)))

def ev : Hom (S I J a k) (Sec.context J.p (k.comp (center I a))) :=
  Sec.extend (space I J a k).projection (evaluate I J a k)

theorem reads :
    Eval (@Model.table _ (model I J)) (env₃ I J a h k) (evid pos)
      ((Meaning.arr (space I J a k) (Y I J a k)).elem (lam (evaluate I J a k))) := by
  let R := space I J a k
  let g := Split.forget R.total
  let e := (env₃ I J a h k).extend R
  refine .lam (T := R) (Z := (Y I J a k).pull R.projection) (s := evaluate I J a k) ?_
  have v : Eval (@Model.table _ (model I J)) e (.var 2)
      (((T I).pull g).elem ((arg I a).pull g)) := .var _ 2
  exact Probe.twiceAt (T I) (out I a) (Z I J a k) (arg I a) (Lines.idArg I a) (.id _)
    (Eval.var _ 0) v (readId I J a WF.nil g v)

include h in
theorem equivalence : Levelwise (ev I J a k) := by
  let Z := Y I J a k
  let R := space I J a k
  let l := legal₃ I J a h k
  have z : Named (@Model.table _ (model I J)) (env₃ I J a h k) tgt Z :=
    .inst WF.nil (familyName I J a h k) (rootRead I J a h k)
  let s : (Meaning.arr R Z).Value := lam (evaluate I J a k)
  have j := name I J a h k
  have v := Meaning.weak (M := model I J) (s := s) l typed
    (cov.family.instantiate basePoint.regular.ctx (rootTyped basePoint)) j z
    (readBy (M := model I J) (s := s) l computes (.pi j (z.shift WF.nil R)) (reads I J a h k))
    (Dependent.theorem95 (model I J) cov basePoint)
  have w : Meaning.body R Z s = evaluate I J a k :=
    piBeta (p := R.d.p) (a := R.name) (evaluate I J a k)
  change Levelwise (Fibers.total (Meaning.body R Z s)) at v
  rw [w] at v
  exact v

end Curried

end
end RSTT.Simplicial.Split.External.DepTransfer
