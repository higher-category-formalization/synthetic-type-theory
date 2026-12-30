import ModalUniverses.DiagramPower

/-! Abstraction of the one-arrow syntax over a diagram shape. Evaluation
of beta and eta gives the two inverse homotopies for the comparison. -/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Transfer.Reedy RSTT.Simplicial.Families RSTT.Simplicial.Split
open RSTT.Simplicial.Transfer.Geometric RSTT.Simplicial.Families.Covariant
open RSTT.Simplicial.UniverseExtension Inverse
open RSTT.ModalSTT RSTT.ModalSTT.Directed
open Lock Rules OpenCodes.Geometry
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
namespace Diagrams
namespace Internal
open RSTT.Simplicial.DirectedUniverse.Modal
universe i
variable {C W : Double.{u+1}} {I : Type i} (F : I → Hom C Spaces.{u})

abbrev Ty (a b : I) (k : DU.Kind) :=
  Sections.obj (DU.ends k) (pair (F a) (F b))
abbrev vars (W : Double.{u+1}) : DU.Scope I := fun a b k => Hom W (Ty F a b k)

def env (W : Double.{u+1}) : DU.Env (vars F W) (prod W C) where
  code a := (F a).comp (snd W C)
  val v := (Sections.body v).map
  fixed v := (Sections.body v).lies

variable {a b : I} {k : DU.Kind}

def denote (t : DU.Expr (vars F W) a b k) : Hom W (Ty F a b k) :=
  Sections.bind ⟨DU.eval (env F W) t,DU.endpoints _ t⟩

theorem compute (t : DU.Expr (vars F W) a b k) :
    (Sections.body (denote F t)).map = DU.eval (env F W) t :=
  congrArg Sec.map (Sections.beta (q:=DU.ends k) (a:=pair (F a) (F b))
    ⟨_,DU.endpoints (env F W) t⟩)

def trans {x y : DU.Expr (vars F W) a b k} (d : DU.Path x y) :
    Deformation (denote F x) (denote F y) := by
  let p := DU.path (env F W) d
  exact Sections.abstractPath
    ⟨p.run,p.start.trans (compute F x).symm,p.finish.trans (compute F y).symm⟩
    (p.fixed.trans (congrArg (fun z => Hom.comp z (fst _ Vertical.interval))
      (DU.endpoints (env F W) x)))

theorem var (v : Hom W (Ty F a b k)) : denote F (.var v) = v :=
  Sections.ext (compute F (.var v))

theorem act (t : DU.Expr (vars F W) a b .edge) :
    denote F (.act t) = (components (F a) (F b)).comp (denote F t) :=
  Sections.ext ((compute _ _).trans ((congrArg Action.comparison.comp (compute F t).symm).trans
    (Sections.compute _ Action.endpoints_eq _).symm))

theorem classify (t : DU.Expr (vars F W) a b .fn) :
    denote F (.glue t) = (glue (F a) (F b)).comp (denote F t) :=
  Sections.ext ((compute _ _).trans ((congrArg inverse.comp (compute F t).symm).trans
    (Sections.compute _ inverse_over _).symm))

theorem transfer (a b : I) : Levelwise (components (F a) (F b)) := by
  let e : DU.Expr (vars F (arrows (F a) (F b))) a b .edge := .var (.id _)
  let t : DU.Expr (vars F (transformations (F a) (F b))) a b .fn := .var (.id _)
  have h := trans F (.eta e)
  have j := trans F (.beta t)
  unfold e at h
  unfold t at j
  rw [classify,act,var] at h
  rw [act,classify,var] at j
  exact Deformation.weak (g:=glue (F a) (F b)) h j

theorem at_codes {th : ModalTheory} {g : Raw} {D : Scope th g}
    {ρ : Nat → Value.{u+1}} {G : World.{u+1}} (r : Reading ρ D G) (a b : Code D) :
    Levelwise (components (r.name a) (r.name b)) := transfer r.name a b

end Internal
open Presentation

/-- The function represented by a diagram arrow computes transport at
an arbitrary point of W × C using the very same lift as naturality. -/
theorem compute_transport {C W Z : Double.{u+1}} (a b : Hom C Spaces.{u})
    (t : Hom W (arrows a b)) (p : Hom Z (prod W C))
    (x : Sec pointed ((a.comp (snd W C)).comp p)) :
    let d := Sections.body t
    let k := dependent a b W ((components a b).comp t)
    let i : Hom Z Action.initialData := Sec.extend (d.map.comp p)
      ⟨x.map,x.lies.trans (congrArg (fun h => Hom.comp (Hom.comp (fst _ _) h) p)
        d.lies.symm)⟩
    (apply k p x).map = Action.value.map.comp i := by
  intro d k i
  have e := Sections.compute Action.comparison Action.endpoints_eq t
  let s : Sec Triangle.Based.endpoints ((pair a b).comp (snd W C)) :=
    ⟨Action.comparison.comp d.map,d.lies⟩
  have h : Sections.body ((components a b).comp t) = s := Sec.ext e
  have hk : k = (fields (a.comp (snd W C)) (b.comp (snd W C))).symm s :=
    congrArg (fields (a.comp (snd W C)) (b.comp (snd W C))).symm h
  rw [hk]
  apply Hom.ext
  intro m n z
  apply inclusionSquare.ext
  · exact (Hom.at (apply ((fields (a.comp (snd W C)) (b.comp (snd W C))).symm s) p x).lies z).trans ((Hom.at (congrArg
      (fun f => Hom.comp (Hom.comp (snd _ _) f) p) d.lies) z).symm.trans
        (Hom.at Action.value.lies (i.app z)).symm)
  · let j := ((represented (Action.codes.comp (pair (a.comp (snd W C)) (b.comp (snd W C))))).trans
      (paired (pair (a.comp (snd W C)) (b.comp (snd W C))))).symm s
    have η := inclusionSquare.eta (a:=(b.comp (snd W C)).comp (Sec.drop pointed (a.comp (snd W C))))
      (j.pull (Codes.Change.pack inclusionSquare (a.comp (snd W C))))
    exact (Hom.at (congrArg Sec.map η) ((Sec.extend p x).app z)).trans
      (Hom.at Action.evaluate (i.app z))

end Diagrams
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel
