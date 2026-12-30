import DependentTransfer.Coefficient
import YonedaGeometry.Dependent

namespace RSTT.Simplicial.Split.External.DepTransfer
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
open Segal.Yoneda
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
set_option maxRecDepth 4096

namespace Single
variable (A : FamilyAt terminal.{u}) (D : FamilyAt A.total) {W V : Double.{u}}

def insert (W : Double.{u}) : Hom (prod W A.total) (A.pull (Split.forget W)).total :=
  Sec.extend (fst W A.total) ((fresh A.forget).pull (snd W A.total))

def remove (W : Double.{u}) : Hom (A.pull (Split.forget W)).total (prod W A.total) :=
  Families.pair (A.pull (Split.forget W)).projection (Probe.up A (Split.forget W))

def sections (W : Double.{u}) :
    Hom W (A.pi D).total ≃ Sec D.d.p (D.name.comp (snd W A.total)) :=
  ((Probe.points (A.pi D) W).trans (Probe.unpack A D (Split.forget W))).trans {
    toFun := fun s => s.pull (insert A W)
    invFun := fun s => s.pull (remove A W)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem natural (b : Hom W (A.pi D).total) (k : Hom V W) :
    sections A D V (b.comp k) = (sections A D W b).pull (over k A.total) :=
  Sec.ext (congrArg (fun s => (Sec.map s).comp (insert A V))
    (Probe.natural A D (Split.forget W) (Probe.points _ W b) k))

end Single


variable (I J : Input.{u}) (a : Hom terminal I.X)
  (h : IsReedyLeftFibration (map J.p))
variable (k : Hom (U I a).total J.X)

abbrev S := (maps I J a k).total
abbrev sections := Single.sections (U I a) (J.atMap k)
abbrev atRoot (W : Double.{u}) :=
  Families.pair (.id W) ((center I a).comp (Split.forget W))

def evaluate : Sec J.p ((k.comp (center I a)).comp (maps I J a k).projection) := by
  let z := (sections I J a k _ (.id _)).pull (atRoot I a _)
  exact ⟨z.map,z.lies.trans (congrArg (k.comp (center I a)).comp
    (Free.intoTerminal (Split.forget _) (maps I J a k).projection))⟩

def ev : Hom (S I J a k) (Sec.context J.p (k.comp (center I a))) :=
  Sec.extend (maps I J a k).projection (evaluate I J a k)

theorem evalAt {W} (b : Hom W (S I J a k)) :
    (Sec.var J.p (k.comp (center I a))).map.comp ((ev I J a k).comp b) =
      (sections I J a k W b).map.comp (atRoot I a W) := by
  have q := Single.natural (U I a) (J.atMap k) (.id _) b
  exact congrArg (fun s => (Sec.map s).comp (atRoot I a W)) q.symm

abbrev Y := J.atMap (k.comp (center I a))

theorem reads :
    Eval (@Model.table _ (model I J)) (env₃ I J a h k) (InitialObject.eval (root (.var 1)))
      ((Meaning.arr (maps I J a k) (Y I J a k)).elem (lam (evaluate I J a k))) := by
  let R := maps I J a k
  refine .lam (T := R) (Z := (Y I J a k).pull R.projection) (s := evaluate I J a k) ?_
  let g := Split.forget R.total
  have j := Probe.call (U I a) (J.atMap k) g (Probe.points R _ (.id _)) ((pivot I a).pull g)
    (e := (env₃ I J a h k).extend R) (t := @Model.table _ (model I J)) (.var _ 0)
    (x := (root (.var 1)).sub .shift) ?_
  · exact j
  · have r : Reindexes (@Model.table _ (model I J)) (env₃ I J a h k)
        ((env₃ I J a h k).extend R) Point.var TSub.shift R.projection :=
      ⟨⟨.id WF.nil,rfl⟩,fun i => Eval.var _ i.succ⟩
    have q := (rootRead I J a h k).action r
    rw [Tm.ps_id] at q
    exact q

include h in
theorem equivalence : Levelwise (ev I J a k) := by
  let T := maps I J a k
  let Z := Y I J a k
  let s : (Meaning.arr T Z).Value := lam (evaluate I J a k)
  have v := Meaning.weak (M := model I J) (s := s)
    (legal₃ I J a h k) (InitialObject.evaluation cov.family (rootTyped basePoint))
    (cov.family.instantiate basePoint.regular.ctx (rootTyped basePoint))
    (.pi (cosliceName I J a h k) (familyName I J a h k))
    (.inst WF.nil (familyName I J a h k) (rootRead I J a h k))
    (reads I J a h k) (Dependent.uncurried (model I J) cov basePoint).1
  have e : Meaning.body T Z s = evaluate I J a k :=
    piBeta (p := T.d.p) (a := T.name) (evaluate I J a k)
  change Levelwise (Fibers.total (Meaning.body T Z s)) at v
  rw [e] at v
  exact v

end
end RSTT.Simplicial.Split.External.DepTransfer
