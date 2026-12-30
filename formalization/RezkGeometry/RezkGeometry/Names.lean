import RezkTransfer
import RelativeYoneda
import ReedyModel.Parameter.Triangle

/-! Reading a free type and its edges in arbitrary contexts over the empty shape stage. -/
namespace RSTT.Simplicial.Split.Classified
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
open RSTT.RezkComparison RSTT.RezkComparison.Fillers
open Pasting External
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {X W V : Double.{u}} (h : IsReedyFibrant (obj X))

abbrev B := arityBase (language [Free.slot]) Free.slot
abbrev model := FreeSegal.reader h
abbrev T (W : Double.{u}) : FamilyAt W := Tagged.Ty.leaf 0 (constant h).d (Split.forget W)
abbrev edge (x y : Hom W X) : FamilyAt W :=
  Tagged.Ty.extension endIn (T h (prod W Line)) ⟨Pasting.ends x y,rfl⟩

variable {m : Nat} {Γ : Ctx sig 0 m} {e : Env (stage B) m W}
  {i j k : Fin m} {ρ : PSub sig 0 0} {τ : TSub sig 0 0 m}
  {x y z : Hom W X}

theorem tag (e : Env (stage B) m W) (ρ : PSub sig 0 0) (τ : TSub sig 0 0 m) :
    Named (@(model h).table) e (.symbol 0 ρ τ) (T h W) :=
  Named.fromEntry (t := @(model h).table) Free.found
    (show (model h).table Free.found = FreeSegal.entry h from Table.snoc_last Table.empty (FreeSegal.entry h))
    (ρ := ρ) (σ := τ) (g := Free.empty.comp (Split.forget W))
    (Input.goes e ρ WF.nil _ _) (fun i => Fin.elim0 i)

def Vertex (e : Env (stage B) m W) (i : Fin m) (x : Hom W X) :=
  e.vars i = Tagged.Elem.mk (T h W).tag x

theorem Vertex.wk {Z : FamilyAt W} (a : Vertex h e i x) :
    Vertex h (e.extend Z) i.succ (x.comp Z.projection) :=
  congrArg (fun u => Tagged.Elem.pull u Z.projection) a

theorem newest (e : Env (stage B) m W) :
    Vertex h (e.extend (T h W)) 0 (element h W) := rfl

theorem lineName (s : Legal (@(model h).table) Γ e)
    (a : HasType B Γ (.var i) (.symbol 0 ρ τ)) (b : HasType B Γ (.var j) (.symbol 0 ρ τ))
    (p : Vertex h e i x) (q : Vertex h e j y) :
    Named (@(model h).table) e (hom (.symbol 0 ρ τ) (.var i) (.var j)) (edge h x y) := by
  refine Lines.withBoundary (model h) (Z := T h (prod W Line)) (b := ⟨Pasting.ends x y,rfl⟩)
    (z := Segal.ends (.var i) (.var j) (.var 0)) (Y := (Ty.symbol 0 ρ τ).ps .weaken) s
    (homForm a b) (FreeSegal.Transport.enter (model h) WF.nil (tag h e ρ τ) (F := line)) ?_
  intro c v
  have l := Lines.readVar (M := model h)
    (Glue.betaL (genericMember WF.nil lo) (Ext.restrict WF.nil Lines.left v))
  have r := Lines.readVar (M := model h)
    (Glue.betaR (genericMember WF.nil hi) (Ext.restrict WF.nil Lines.right v))
  let z := point (D := lo) e.pts typedZero ⟨WF.nil,.refl typedZero⟩
  let o := point (D := hi) e.pts typedOne ⟨WF.nil,.refl typedOne⟩
  have k : c.map.comp (pin _ low) = x :=
    Lines.proj (k := (T h W).tag) (congrArg (fun s => Tagged.Elem.pull s (Families.pair (.id _) z))
      (l.trans (congrArg (fun s => Tagged.Elem.pull s (fst W (geo lo))) p)))
  have d : c.map.comp (pin _ high) = y :=
    Lines.proj (k := (T h W).tag) (congrArg (fun s => Tagged.Elem.pull s (Families.pair (.id _) o))
      (r.trans (congrArg (fun s => Tagged.Elem.pull s (fst W (geo hi))) q)))
  apply Sec.ext
  apply endsCover.ext
  · exact Hom.ext fun t => (Hom.at k t.1).trans (Hom.at (ends_low _ _) t.1).symm
  · exact Hom.ext fun t => (Hom.at d t.1).trans (Hom.at (ends_high _ _) t.1).symm

end
end RSTT.Simplicial.Split.Classified
