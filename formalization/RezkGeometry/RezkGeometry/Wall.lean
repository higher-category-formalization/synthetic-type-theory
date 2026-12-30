import RezkGeometry.Names

/-! The rim of a read triangle, including a degenerate long edge. -/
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

variable {m : Nat} {Γ : Ctx sig 0 m} {e : Env (stage B) m W}
  {i j k : Fin m} {ρ : PSub sig 0 0} {τ : TSub sig 0 0 m}
  {x y z : Hom W X}

variable {a b c f g : Tm sig 0 m}
abbrev LineTerm (e : Env (stage B) m W) (f : Tm sig 0 m) (d : Pasting.Path W X) :=
  Eval (@(model h).table) (e.over line) f.openSection
    ((T h (prod W Line)).elem ⟨d,rfl⟩)

theorem atPoint {K : Shape (power 2)} {s : Point sig 1} {d : Pasting.Path W X}
    (u : Segal.Edge B Γ (.symbol 0 ρ τ) a b f) (q : LineTerm h e f d)
    (t : Typed (B.over K).cube s interval)
    {z : Hom (prod W (geo K)) X} (p : Eval (@(model h).table) (e.over K)
      (.eval (f.ps .weaken) s) ((T h _).elem ⟨z,rfl⟩)) :
    z = d.comp (Families.pair (fst _ _) (point (D := line) (e.over K).pts t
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
  have j := q.action (show Reindexes (@(model h).table) (e.over line) (e.over K) (Fin.cases s PSub.weaken) Tm.var k from
    ⟨r,fun l => .var _ l⟩)
  simp only [Tm.openSection,Tm.ps,Tm.ps_comp,Tm.sub_id] at j
  exact Lines.proj (k := (T h _).tag) (p.agree j (u.enter K).src.regular.ctx.wf rfl ((u.enter K).eval t))

theorem varLine {d : Pasting.Path W X}
    (l : Legal (@(model h).table) Γ e)
    (t : Segal.Edge B Γ (.symbol 0 ρ τ) (.var i) (.var j) (.var k))
    (u : Vertex h e i x) (v : Vertex h e j y)
    (r : e.vars k = Tagged.Elem.mk (edge h x y).tag (curry d)) :
    LineTerm h e (.var k) d := by
  obtain ⟨s,p⟩ := Reads.atName (((model h).result t.arrow).2 l) WF.nil t.arrow.regular.out
    (lineName h l t.src t.tgt u v)
  have eq : s.map = curry d := Lines.proj ((Lines.readVar (M := model h) p).trans r)
  have t' := Ext.openSection WF.nil endIn (T h (prod W Line)) ⟨Pasting.ends x y,rfl⟩ p
  have b : (Extension.openBody (p := (T h (prod W Line)).d.p) (i := endsIn)
      (a := (T h (prod W Line)).name) (b := ⟨Pasting.ends x y,rfl⟩) s).sectionOn =
      (⟨d,rfl⟩ : (T h (prod W Line)).Value) :=
    Sec.ext ((congrArg uncurry eq).trans (uncurry_curry _))
  unfold LineTerm
  rw [← b]
  exact t'

theorem idLine (l : Legal (@(model h).table) Γ e) (t : HasType B Γ (.var i) (.symbol 0 ρ τ))
    (u : Vertex h e i x) :
    LineTerm h e (identity (.var i)) (x.comp (fst _ _)) := by
  let a := idEdge t
  obtain ⟨s,p⟩ := Reads.atName (((model h).result a.arrow).2 l) WF.nil a.arrow.regular.out
    (lineName h l t t u u)
  have j := p.invertExt.2.2
  have r := Lines.readVar (M := model h) j
  have eq : uncurry s.map = x.comp (fst _ _) :=
    Lines.proj (k := (T h _).tag) (r.trans (congrArg (fun z => Tagged.Elem.pull z (fst W Line)) u))
  have t' := Ext.openSection WF.nil endIn (T h (prod W Line)) ⟨Pasting.ends x x,rfl⟩ p
  have b : (Extension.openBody (p := (T h (prod W Line)).d.p) (i := endsIn)
      (a := (T h (prod W Line)).name) (b := ⟨Pasting.ends x x,rfl⟩) s).sectionOn =
      (⟨x.comp (fst _ _),rfl⟩ : (T h (prod W Line)).Value) := Sec.ext eq
  unfold LineTerm
  rw [← b]
  exact t'

end
end RSTT.Simplicial.Split.Classified
