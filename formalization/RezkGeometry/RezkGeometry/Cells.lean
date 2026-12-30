import RezkGeometry.Wall

/-! The three edge restrictions characterize a triangle over every parameter. -/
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

structure Edges (W X : Double.{u}) where
  f : Pasting.Path W X
  g : Pasting.Path W X
  d : Pasting.Path W X
  mid : tgt f = src g
  left : src d = src f
  right : tgt d = tgt g

abbrev Edges.spine (d : Edges W X) : Spine W X := ⟨d.f,d.g,d.mid⟩
abbrev Edges.rim (d : Edges W X) := d.spine.frame d.d d.left d.right

def cell (d : Edges W X) : FamilyAt W :=
  Tagged.Ty.extension Segal.rimIn (T h (prod W Triangle)) ⟨d.rim,rfl⟩

abbrev bottomFace (r : Hom (prod V Triangle) X) := r.comp (Families.base V (hornIn.comp bottom))
abbrev sideFace (r : Hom (prod V Triangle) X) := r.comp (Families.base V (hornIn.comp side))
abbrev longFace (r : Hom (prod V Triangle) X) := r.comp (Families.base V (Pasting.rimIn.comp long))

def fits (d : Edges W X) (a : Hom V W) (r : Hom (prod V Triangle) X) :=
  bottomFace r = d.f.comp (over a Line) ∧ sideFace r = d.g.comp (over a Line) ∧
  longFace r = d.d.comp (over a Line)

theorem wall_iff (d : Edges W X) (a : Hom V W) (r : Hom (prod V Triangle) X) :
    r.comp (Families.base V Pasting.rimIn) = d.rim.comp (over a Rim) ↔ fits d a r := by
  let u := d.rim.comp (over a Rim)
  have l : u.comp (Families.base V long) = d.d.comp (over a Line) :=
    congrArg (fun k => Hom.comp k (over a Line)) (d.spine.on_long d.d d.left d.right)
  have s : u.comp (Families.base V short) = d.spine.elbow.comp (over a Horn) :=
    congrArg (fun k => Hom.comp k (over a Horn)) (d.spine.on_short d.d d.left d.right)
  have i : (u.comp (Families.base V short)).comp (Families.base V bottom) = d.f.comp (over a Line) :=
    (congrArg (fun k => Hom.comp k (Families.base V bottom)) s).trans
      (congrArg (fun k => Hom.comp k (over a Line)) d.spine.on_bottom)
  have j : (u.comp (Families.base V short)).comp (Families.base V side) = d.g.comp (over a Line) :=
    (congrArg (fun k => Hom.comp k (Families.base V side)) s).trans
      (congrArg (fun k => Hom.comp k (over a Line)) d.spine.on_side)
  constructor
  · intro e
    exact ⟨(congrArg (fun k => Hom.comp (Hom.comp k (Families.base V short)) (Families.base V bottom)) e).trans i,
      (congrArg (fun k => Hom.comp (Hom.comp k (Families.base V short)) (Families.base V side)) e).trans j,
      (congrArg (fun k => Hom.comp k (Families.base V long)) e).trans l⟩
  · rintro ⟨p,q,b⟩
    exact rimCover.ext (b.trans l.symm) (hornCover.ext (p.trans i.symm) (q.trans j.symm))

abbrev read (d : Edges W X) (b : Hom V (cell h d).total) :=
  openAt h Segal.rimIn d.rim b

theorem restriction (d : Edges W X) (b : Hom V (cell h d).total) :
    fits d ((cell h d).projection.comp b) (read h d b) :=
  (wall_iff d _ _).mp (Pasting.wall h Segal.rimIn d.rim b)

def realize (d : Edges W X) (a : Hom V W) (r : Hom (prod V Triangle) X)
    (q : fits d a r) : Hom V (cell h d).total :=
  fill h Segal.rimIn d.rim a r ((wall_iff d a r).mpr q)

theorem recover (d : Edges W X) (a : Hom V W) (r : Hom (prod V Triangle) X)
    (q : fits d a r) : read h d (realize h d a r q) = r :=
  fill_open h Segal.rimIn d.rim _ _ _

variable {m : Nat} {Γ : Ctx sig 0 m} {e : Env (stage B) m W}
  {i j k : Fin m} {ρ : PSub sig 0 0} {τ : TSub sig 0 0 m}
  {x y z : Hom W X}

variable {a b c f g r : Tm sig 0 m}
theorem cellName (l : Legal (@(model h).table) Γ e)
    (u : Segal.Edge B Γ (.symbol 0 ρ τ) a b f)
    (v : Segal.Edge B Γ (.symbol 0 ρ τ) b c g)
    (w : Segal.Edge B Γ (.symbol 0 ρ τ) a c r)
    (d : Edges W X) (p : LineTerm h e f d.f) (q : LineTerm h e g d.g)
    (s : LineTerm h e r d.d) :
    Named (@(model h).table) e (hom₂ (.symbol 0 ρ τ) f g r) (cell h d) := by
  have z := (Fillers.wall u v w).openExt.boundary
  have k : Named (@(model h).table) (e.over triangle) ((Ty.symbol 0 ρ τ).ps .weaken)
      (T h (prod W Triangle)) := FreeSegal.Transport.enter (model h) WF.nil (tag h e ρ τ)
  obtain ⟨y,j⟩ := Reads.atName (((model h).result z).2 (l.over WF.nil Segal.rim))
    z.regular.ctx.wf z.regular.out (Ext.restrictName WF.nil Segal.rimIn _ k)
  suffices b : y = ⟨d.rim,rfl⟩ by
    cases b
    exact .ext Segal.rimIn k j
  have j₁ := Glue.betaL (genericMember WF.nil Simplicial.diagonal)
    (Ext.restrict WF.nil (Shape.Inclusion.unionLeft Simplicial.diagonal horn₂₁) j)
  have j₂ := Glue.betaR (genericMember WF.nil horn₂₁)
    (Ext.restrict WF.nil (Shape.Inclusion.unionRight Simplicial.diagonal horn₂₁) j)
  have j₃ := Glue.betaR (genericMember WF.nil south)
    (Ext.restrict WF.nil (Shape.Inclusion.unionRight east south) j₂)
  have j₄ := Glue.betaL (genericMember WF.nil east)
    (Ext.restrict WF.nil (Shape.Inclusion.unionLeft east south) j₂)
  apply Sec.ext
  apply rimCover.ext
  · refine Eq.trans ?_ (d.spine.on_long d.d d.left d.right).symm
    have u₁ := atPoint h w s (K := Simplicial.diagonal) (s := fstP) (.fst (.var 0)) j₁
    exact Hom.ext fun x => Hom.at u₁ (x.1,⟨.pair x.2.val x.2.val,.pair x.2.property.1 x.2.property.1,rfl⟩)
  · refine Eq.trans ?_ (d.spine.on_short d.d d.left d.right).symm
    apply hornCover.ext
    · refine Eq.trans ?_ d.spine.on_bottom.symm
      have u₂ := atPoint h u p (K := south) (s := fstP) (.fst (.var 0)) j₃
      exact Hom.ext fun {m n} x => Hom.at u₂ (x.1,⟨.pair x.2.val (.atom (0 : Fin (m+2))),
        .pair x.2.property.1 (.atom trivial),rfl⟩)
    · refine Eq.trans ?_ d.spine.on_side.symm
      have u₃ := atPoint h v q (K := east) (s := sndP) (.snd (.var 0)) j₄
      exact Hom.ext fun {m n} x => Hom.at u₃ (x.1,⟨.pair (.atom (Fin.last (m+1))) x.2.val,
        .pair (.atom trivial) x.2.property.1,rfl⟩)

end
end RSTT.Simplicial.Split.Classified
