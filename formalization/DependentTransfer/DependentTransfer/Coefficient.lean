import DependentTransfer.Boundary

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
variable (k : Hom (U I a).total J.X)

abbrev fn := Meaning.arr (U I a) (J.baseTy terminal)
abbrev graphValue : ((J.baseTy terminal).pull (U I a).projection).Value := ⟨k,rfl⟩
abbrev funValue : (fn I J a).Value := lam (graphValue I J a k)
abbrev env₃ := supply (T := fn I J a) (env₂ I J a h) (funValue I J a k)
abbrev maps := (U I a).pi (J.atMap k)
abbrev center := graph (pivot I a)

theorem fnName : Named (@Model.table _ (model I J)) (env₂ I J a h) K (fn I J a) :=
  .pi (domainName I J a h)
    (((J.baseName (env₂ I J a h) _ _ WF.nil).weaken (keeps I J)).shift WF.nil (U I a))

theorem legal₃ : Legal (@Model.table _ (model I J)) context (env₃ I J a h k) :=
  extendInput (M := model I J) WF.nil (legal₂ I J a h) (fnName I J a h) (funValue I J a k)

theorem cosliceName :
    Named (@Model.table _ (model I J)) (env₃ I J a h k)
      (coslice (X₂.sub TSub.shift) (.var 1)) (U I a) := by
  have w := name_pull (M := model I J) WF.nil ((domainName I J a h).shift WF.nil (fn I J a))
    (graph (funValue I J a k))
  rw [show C = coslice X₂ (.var 0) from rfl, coslice_sub] at w
  exact w

theorem familyAt {B : Open.Stage 0} {m} {W : Double.{u}} (e : Env B m W)
    (wf : WF B.cube B.faces) {r : PSub sig 0 0} {s : TSub sig 0 1 m}
    (x : (J.baseTy W).Value)
    (z : Eval (@Model.table _ (model I J)) e (s 0) ((J.baseTy W).elem x)) :
    Named (@Model.table _ (model I J)) e (.symbol 1 r s) (J.atMap x.map) := by
  let g := Sec.extend (Free.empty.comp (Split.forget W)) (p := J.firstTy.d.p)
    (a := J.firstTy.name) x
  refine Named.fromEntry (t := @Model.table _ (model I J))
    (Table.keep Free.slot (Table.last [Free.slot] arity))
    ((Table.snoc_keep (@J.model.table) (FreeSegal.entry I.h) _).trans J.secondEq)
    (ρ := r) (σ := s) (g := g) (Input.goes e r wf _ _) ?_
  intro i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact z

theorem readFunction :
    Eval (@Model.table _ (model I J)) ((env₃ I J a h k).extend (U I a))
      ((Tm.var 0).expand) ((J.baseTy (U I a).total).elem (graphValue I J a k)) := by
  let Z := (J.baseTy terminal).pull (U I a).projection
  let T := U I a
  let g := T.projection
  let v := fresh T.forget
  let s := funValue I J a k
  have j := Eval.app (T := T.pull g) (Z := Z.pull (Probe.up T g))
    (e := (env₃ I J a h k).extend T) (t := @Model.table _ (model I J))
    (s := Naturality.piPull T Z s g) (r := v) (Eval.var _ 1) (Eval.var _ 0)
  rw [← Naturality.applyAt_pull] at j
  have w : applyAt Z.name s = graphValue I J a k := piBeta (graphValue I J a k)
  rw [w] at j
  exact j

theorem familyName :
    Named (@Model.table _ (model I J)) ((env₃ I J a h k).extend (U I a)) P (J.atMap k) := by
  apply familyAt I J _ WF.nil (graphValue I J a k)
  exact readFunction I J a h k

theorem rootRead :
    Eval (@Model.table _ (model I J)) (env₃ I J a h k) (root (.var 1))
      ((U I a).elem (pivot I a)) :=
  Eval.pair (T := T I) (Z := out I a) (s := arg I a) (r := Lines.idArg I a) (.var _ 1)
    (readId I J a WF.nil (.id _) (.var _ 1))

end
end RSTT.Simplicial.Split.External.DepTransfer
