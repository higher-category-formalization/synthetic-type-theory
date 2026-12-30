import ClosedGeometry.Vertices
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

variable {a b c f g : Tm sig 0 m}
abbrev LineTerm (w : IsReedyFibrant (obj E)) (e : Env (stage B) m W) (f : Tm sig 0 m) (d : Pasting.Path W h.total) :=
  Eval (@(Classified.model w).table) (e.over line) f.openSection
    ((fam h (prod W Line)).elem (pointAt h d))

theorem atPoint {K : Shape (power 2)} {s : Point sig 1} {d : Pasting.Path W h.total}
    (u : Segal.Edge B Γ Y a b f) (q : LineTerm h w e f d)
    (t : Typed (B.over K).cube s interval)
    {z : Hom (prod W (geo K)) h.d.E} {s' : h.d.p.comp z = (fam h _).name} (p : Eval (@(Classified.model w).table) (e.over K)
      (.eval (f.ps .weaken) s) ((fam h _).elem ⟨z,s'⟩)) :
    z = (raw h d).comp (Families.pair (fst _ _) (point (D := line) (e.over K).pts t
      ⟨(u.enter K).src.regular.ctx.wf,.truth⟩)) := by
  let y := point (D := line) (e.over K).pts t ⟨(u.enter K).src.regular.ctx.wf,.truth⟩
  let k := Families.pair (fst _ _) y
  have r : Goes (e.over line) (e.over K) (Fin.cases s PSub.weaken) k := by
    refine ⟨BaseMap.assign (.enter WF.nil K) t ⟨(u.enter K).src.regular.ctx.wf,.truth⟩,?_⟩
    apply Hom.ext
    intro m n a
    apply Subtype.ext
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact Fin.elim0 j
  have j := q.action (show Reindexes (@(Classified.model w).table) (e.over line) (e.over K) (Fin.cases s PSub.weaken) Tm.var k from
    ⟨r,fun l => .var _ l⟩)
  simp only [Tm.openSection,Tm.ps,Tm.ps_comp,Tm.sub_id] at j
  exact Lines.proj (k := (fam h _).tag) (p.agree j (u.enter K).src.regular.ctx.wf
    (congrArg (Tagged.Ty.mk h.tag) (s'.trans ((pointAt h d).pull k).lies.symm)) ((u.enter K).eval t))

variable (N : Named (@(Classified.model w).table) e Y (fam h W))
include N in
theorem varLine {d : Pasting.Path W h.total}
    (l : Legal (@(Classified.model w).table) Γ e)
    (t : Segal.Edge B Γ Y (.var i) (.var j) (.var k))
    (u : Vertex h e i x) (v : Vertex h e j y)
    (r : e.vars k = Tagged.Elem.mk (edge h x y).tag (curry (raw h d))) :
    LineTerm h w e (.var k) d := by
  obtain ⟨s,p⟩ := Reads.atName (((Classified.model w).result t.arrow).2 l) WF.nil t.arrow.regular.out
    (lineName h N l t.src t.tgt u v)
  have eq : s.map = curry (raw h d) := Lines.proj ((Lines.readVar (M := Classified.model w) p).trans r)
  have t' := Ext.openSection WF.nil endIn (fam h (prod W Line)) (pointAt h (Pasting.ends x y)) p
  have b : (Extension.openBody (p := (fam h (prod W Line)).d.p) (i := endsIn)
      (a := (fam h (prod W Line)).name) (b := (pointAt h (Pasting.ends x y))) s).sectionOn =
      ((pointAt h d) : (fam h (prod W Line)).Value) :=
    Sec.ext ((congrArg uncurry eq).trans (uncurry_curry _))
  unfold LineTerm
  rw [← b]
  exact t'

include N in
theorem idLine (l : Legal (@(Classified.model w).table) Γ e) (t : HasType B Γ (.var i) Y)
    (u : Vertex h e i x) :
    LineTerm h w e (identity (.var i)) (x.comp (fst _ _)) := by
  let a := idEdge t
  obtain ⟨s,p⟩ := Reads.atName (((Classified.model w).result a.arrow).2 l) WF.nil a.arrow.regular.out
    (lineName h N l t t u u)
  have j := p.invertExt.2.2
  have r := Lines.readVar (M := Classified.model w) j
  have eq : uncurry s.map = (raw h x).comp (fst _ _) :=
    Lines.proj (k := (fam h _).tag) (r.trans (congrArg (fun z => Tagged.Elem.pull z (fst W Line)) u))
  have t' := Ext.openSection WF.nil endIn (fam h (prod W Line)) (pointAt h (Pasting.ends x x)) p
  have b : (Extension.openBody (p := (fam h (prod W Line)).d.p) (i := endsIn)
      (a := (fam h (prod W Line)).name) (b := (pointAt h (Pasting.ends x x))) s).sectionOn =
      (pointAt h (x.comp (fst _ _)) : (fam h (prod W Line)).Value) := Sec.ext eq
  unfold LineTerm
  rw [← b]
  exact t'

end
end RSTT.Simplicial.Split.ClosedGeometry
