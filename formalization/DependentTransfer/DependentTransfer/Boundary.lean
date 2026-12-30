import DependentTransfer.Data

namespace RSTT.Simplicial.Split.External.DepTransfer
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
open Segal.Yoneda
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
set_option maxRecDepth 4096

variable (I J : Input.{u}) (a : Hom terminal I.X)
  (h : IsReedyLeftFibration (map J.p))

open Pasting
open Lines (readVar proj objAt fixed left right withBoundary)
abbrev env := (env₂ I J a h).extend (T I)

theorem readEnds (b : ((family I).pull (Families.base _ endsIn)).Value)
    (v : Eval (@Model.table _ (model I J)) ((env I J a h).over boundary₁) Lines.guard
      (((family I).pull (Families.base _ endsIn)).elem b)) : b = Lines.bdy I a := by
  have l := readVar (M := (model I J)) (Glue.betaL (genericMember WF.nil lo) (Ext.restrict WF.nil left v))
  have r := readVar (M := (model I J)) (Glue.betaR (genericMember WF.nil hi) (Ext.restrict WF.nil right v))
  let e := (env I J a h)
  let z := point (D := lo) e.pts typedZero ⟨WF.nil,.refl typedZero⟩
  let o := point (D := hi) e.pts typedOne ⟨WF.nil,.refl typedOne⟩
  have k : b.map.comp (pin _ low) = fixed I a :=
    Lines.proj (k := (T I).tag) (congrArg (fun s => Tagged.Elem.pull s (Families.pair (.id _) z)) l)
  have j : b.map.comp (pin _ high) = objAt I :=
    Lines.proj (k := (T I).tag) (congrArg (fun s => Tagged.Elem.pull s (Families.pair (.id _) o)) r)
  apply Sec.ext
  apply endsCover.ext
  · exact Hom.ext fun x => (Hom.at k x.1).trans (Hom.at (ends_low _ _) x.1).symm
  · exact Hom.ext fun x => (Hom.at j x.1).trans (Hom.at (ends_high _ _) x.1).symm


theorem domainName : Named (@Model.table _ (model I J)) (env₂ I J a h) C (U I a) := by
  let d := atX.regular.out
  have p := homForm (atX.wk d) d.newest
  have r : Named (@Model.table _ (model I J)) (env₂ I J a h) X₂ (T I) :=
    name_pull (M := model I J) WF.nil ((xName I J h).shift WF.nil (T I)) (graph (arg I a))
  have l := (legal₂ I J a h).snoc WF.nil r
  have u := r.shift WF.nil (T I)
  exact .sigma r (withBoundary (model I J) (Z := family I) (b := Lines.bdy I a) (z := Lines.guard)
    (Y := (X₂.sub TSub.shift).ps .weaken) l p
    (FreeSegal.Transport.enter (model I J) WF.nil u (F := line)) (readEnds I J a h))

variable {W : Double.{u}}
def idBody (g : Hom W terminal.{u}) :
    Open.Body endIn ((family I).pull (over ((graph (arg I a)).comp g) Line))
      ((Lines.bdy I a).pull (over ((graph (arg I a)).comp g) Ends)) := by
  refine ⟨⟨(a.comp g).comp (fst W Line),rfl⟩,Sec.ext ?_⟩
  exact (Pasting.endpoints (fixed I a) (objAt I) ((graph (arg I a)).comp g)
    ((a.comp g).comp (fst W Line))).mpr ⟨rfl,rfl⟩

theorem readId {n m : Nat} {B : Open.Stage n} {e : Open.Env B m W} {x : Tm sig n m}
    (h : WF B.cube B.faces) (g : Hom W terminal.{u})
    (v : Eval (@Model.table _ (model I J)) e x (((T I).pull g).elem ((arg I a).pull g))) :
    Eval (@Model.table _ (model I J)) e (Segal.identity x)
      (((out I a).pull ((graph (arg I a)).comp g)).elem ((Lines.idArg I a).pull g)) := by
  have y := (termMode (@Model.table _ (model I J))).point h v line
  have j := Eval.extLam (e := e) (t := @Model.table _ (model I J)) (x := x.ps .weaken) endIn (idBody I a g) y
  have q := congrArg (Tagged.Elem.mk (out I a).tag) (curry_pre g (a.comp (fst terminal Line)))
  exact Eq.mp (congrArg (Eval (@Model.table _ (model I J)) e (Segal.identity x)) q) j


end
end RSTT.Simplicial.Split.External.DepTransfer
