import ClosedGeometry.Faces
namespace RSTT.Simplicial.Split.ClosedGeometry
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open Parameter.Pasting
open Classified (Edges fits wall_iff bottomFace sideFace longFace)
open Binder
variable {W V : Double.{u}} (h : FamilyAt terminal.{u})

open Classified (B root)
open RSTT.RezkComparison RSTT.RezkComparison.Fillers
open External
variable {E : Double.{u}} {w : IsReedyFibrant (obj E)}
  {m : Nat} {Γ : Ctx sig 0 m} {e : Env (stage B) m W}
  {i j k : Fin m} {Y : Ty sig 0 m}
  {x y z : Hom W h.total}

def Vertex (e : Env (stage B) m W) (i : Fin m) (x : Hom W h.total) :=
  e.vars i = Tagged.Elem.mk (fam h W).tag (raw h x)

theorem Vertex.wk {Z : FamilyAt W} (a : Vertex h e i x) :
    Vertex h (e.extend Z) i.succ (x.comp Z.projection) :=
  congrArg (fun u => Tagged.Elem.pull u Z.projection) a

theorem newest (e : Env (stage B) m W) :
    Vertex h (e.extend (fam h W)) 0 (elementAt h W) := rfl

theorem lineName (N : Named (@(Classified.model w).table) e Y (fam h W))
    (s : Legal (@(Classified.model w).table) Γ e)
    (a : HasType B Γ (.var i) Y) (b : HasType B Γ (.var j) Y)
    (p : Vertex h e i x) (q : Vertex h e j y) :
    Named (@(Classified.model w).table) e (hom Y (.var i) (.var j)) (edge h x y) := by
  refine Lines.withBoundary (Classified.model w) (Z := fam h (prod W Line)) (b := (pointAt h (Pasting.ends x y)))
    (z := Segal.ends (.var i) (.var j) (.var 0)) (Y := Y.ps .weaken) s
    (homForm a b) (FreeSegal.Transport.enter (Classified.model w) WF.nil N (F := line)) ?_
  intro c v
  have l := Lines.readVar (M := Classified.model w)
    (Glue.betaL (genericMember WF.nil lo) (Ext.restrict WF.nil Lines.left v))
  have r := Lines.readVar (M := Classified.model w)
    (Glue.betaR (genericMember WF.nil hi) (Ext.restrict WF.nil Lines.right v))
  let z := point (D := lo) e.pts typedZero ⟨WF.nil,.refl typedZero⟩
  let o := point (D := hi) e.pts typedOne ⟨WF.nil,.refl typedOne⟩
  have k : c.map.comp (pin _ low) = raw h x :=
    Lines.proj (k := (fam h W).tag) (congrArg (fun s => Tagged.Elem.pull s (Families.pair (.id _) z))
      (l.trans (congrArg (fun s => Tagged.Elem.pull s (fst W (geo lo))) p)))
  have d : c.map.comp (pin _ high) = raw h y :=
    Lines.proj (k := (fam h W).tag) (congrArg (fun s => Tagged.Elem.pull s (Families.pair (.id _) o))
      (r.trans (congrArg (fun s => Tagged.Elem.pull s (fst W (geo hi))) q)))
  apply Sec.ext
  apply endsCover.ext
  · exact Hom.ext fun t => (Hom.at k t.1).trans (Hom.at (congrArg (raw h) (ends_low x y)) t.1).symm
  · exact Hom.ext fun t => (Hom.at d t.1).trans (Hom.at (congrArg (raw h) (ends_high x y)) t.1).symm

end
end RSTT.Simplicial.Split.ClosedGeometry
