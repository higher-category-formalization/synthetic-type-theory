import ClosedGeometry.Lines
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

variable {a b c f g r : Tm sig 0 m}
theorem cellName (N : Named (@(Classified.model w).table) e Y (fam h W))
    (l : Legal (@(Classified.model w).table) Γ e)
    (u : Segal.Edge B Γ Y a b f)
    (v : Segal.Edge B Γ Y b c g)
    (chord : Segal.Edge B Γ Y a c r)
    (d : Edges W h.total) (p : LineTerm h w e f d.f) (q : LineTerm h w e g d.g)
    (s : LineTerm h w e r d.d) :
    Named (@(Classified.model w).table) e (hom₂ Y f g r) (cell h d) := by
  have z := (Fillers.wall u v chord).openExt.boundary
  have k : Named (@(Classified.model w).table) (e.over triangle) (Y.ps .weaken)
      (fam h (prod W Triangle)) := FreeSegal.Transport.enter (Classified.model w) WF.nil N
  obtain ⟨y,j⟩ := Reads.atName (((Classified.model w).result z).2 (l.over WF.nil Segal.rim))
    z.regular.ctx.wf z.regular.out (Ext.restrictName WF.nil Segal.rimIn _ k)
  suffices b : y = pointAt h d.rim by
    subst y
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
  · refine Eq.trans ?_ (congrArg (raw h) (d.spine.on_long d.d d.left d.right)).symm
    have u₁ := atPoint h (s' := (y.pull (Families.base W (embed (Shape.Inclusion.unionLeft Simplicial.diagonal horn₂₁)))).lies) chord s (K := Simplicial.diagonal) (s := fstP) (.fst (.var 0)) j₁
    exact Hom.ext fun x => Hom.at u₁ (x.1,⟨.pair x.2.val x.2.val,.pair x.2.property.1 x.2.property.1,rfl⟩)
  · refine Eq.trans ?_ (congrArg (raw h) (d.spine.on_short d.d d.left d.right)).symm
    apply hornCover.ext
    · refine Eq.trans ?_ (congrArg (raw h) d.spine.on_bottom).symm
      have u₂ := atPoint h (s' := (y.pull ((Families.base W (embed (Shape.Inclusion.unionRight Simplicial.diagonal horn₂₁))).comp (Families.base W (embed (Shape.Inclusion.unionRight east south))))).lies) u p (K := south) (s := fstP) (.fst (.var 0)) j₃
      exact Hom.ext fun {m n} x => Hom.at u₂ (x.1,⟨.pair x.2.val (.atom (0 : Fin (m+2))),
        .pair x.2.property.1 (.atom trivial),rfl⟩)
    · refine Eq.trans ?_ (congrArg (raw h) d.spine.on_side).symm
      have u₃ := atPoint h (s' := (y.pull ((Families.base W (embed (Shape.Inclusion.unionRight Simplicial.diagonal horn₂₁))).comp (Families.base W (embed (Shape.Inclusion.unionLeft east south))))).lies) v q (K := east) (s := sndP) (.snd (.var 0)) j₄
      exact Hom.ext fun {m n} x => Hom.at u₃ (x.1,⟨.pair (.atom (Fin.last (m+1))) x.2.val,
        .pair (.atom trivial) x.2.property.1,rfl⟩)

end
end RSTT.Simplicial.Split.ClosedGeometry
