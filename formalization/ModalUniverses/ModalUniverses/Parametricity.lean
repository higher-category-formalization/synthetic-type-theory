import ModalUniverses.Universes

/-! A vertical path with fixed base gives an element of the chosen
ordinary identity family. The comparison applies to dependent displays. -/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Transfer.Reedy RSTT.Simplicial.Families RSTT.Simplicial.Split
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4800

namespace World
open Lock Rules OpenCodes.Geometry

open RSTT.Simplicial.UniverseExtension Inverse

namespace CodesModel
variable {X B E : Double.{u}} {p : Hom E B}

/-- Based induction changes path presentations, preserving endpoints. -/
theorem compare_paths {P Q : Paths p} (hp : Valid P) (hq : Valid Q) :
    ∃ k : Hom P.H Q.H, Q.q.comp k = P.q ∧ k.comp P.r = Q.r := by
  let v := (Sec.var P.source (Hom.id E)).map
  have h : Q.q.comp Q.r = (P.q.comp v).comp (P.reflAt (Hom.id E)) :=
    Q.factors.trans P.factors.symm
  obtain ⟨j,hj,he⟩ := hp.lift_refl (Hom.id E) hq.endpoints Q.r (P.q.comp v) h
  let a : Hom P.H (P.based (Hom.id E)) := Sec.extend P.source ⟨Hom.id _,rfl⟩
  have e : a.comp P.r = P.reflAt (Hom.id E) :=
    Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at P.src z) rfl)
  exact ⟨j.comp a, congrArg (fun z => Hom.comp z a) he, (congrArg j.comp e).trans hj⟩

theorem path_of_deformation {A : TypeOver X} (x y : A.Value)
    (h : Deformation x.map y.map)
    (over : A.d.p.comp h.run = A.name.comp (fst _ Vertical.interval)) :
    Nonempty (TypeOver.identity A x y).Value := by
  let P := Vertical.paths A.d.p
  have l : (postAt Vertical.interval A.d.p).comp (curry h.run) =
      (Vertical.constant A.d.V Vertical.interval).comp A.name :=
    (congrArg curry over).trans (curry_pre A.name (fst A.d.V Vertical.interval))
  let z : Hom X P.H := Sec.extend A.name ⟨curry h.run,l⟩
  have at_i (i : Fin 2) : (Vertical.ev A.d.p i).comp z = h.run.comp (V.endpoint _ i) :=
    Hom.ext fun a => Hom.at (uncurry_curry h.run) (a, Vertical.vertex i)
  have e : P.q.comp z = endpoints x y :=
    Hom.ext fun a => Subtype.ext (Prod.ext (Hom.at ((at_i 0).trans h.start) a)
      (Hom.at ((at_i 1).trans h.finish) a))
  obtain ⟨k,hk,_⟩ := compare_paths (Vertical.valid A.d.ok) (paths_valid A.d)
  exact ⟨⟨k.comp z,(congrArg (fun r => Hom.comp r z) hk).trans e⟩⟩

end CodesModel

end World
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved

/-! The generic naturality square, interpreted before specializing to
the constant endomorphism. Neither a pointwise axiom of parametricity
nor an equation between terms and homotopies is used. -/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Transfer.Reedy RSTT.Simplicial.Families RSTT.Simplicial.Split
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4800

namespace World
open Lock Rules OpenCodes.Geometry

open RSTT.ModalSTT RSTT.Simplicial.UniverseExtension Inverse
open RSTT.Simplicial.Families.Universe
namespace CodesModel

abbrev pairCtx := base.extend points.{u}
abbrev atPoint : Fam pairCtx.{u} := points.pull (World.proj points)
abbrev arg : Val atPoint.{u} := World.top points
abbrev transformations : Fam base.{u} := TypeOver.pi points atPoint
abbrev poly : Fam empty.{u+1} := TypeOver.pi spaces transformations
abbrev oneMore := pairCtx.extend atPoint.{u}
abbrev atLast : Fam oneMore.{u} := atPoint.pull (World.proj atPoint)

def twice (f : Val poly.{u}) : Val atPoint :=
  applyAt atPoint.name (applyAt transformations.name f)

def genericPoint : Hom Marked.{u} pairCtx.obj :=
  let h : Hom Marked.{u} base.obj :=
    Sec.extend (terminalMap _) ⟨pointed,rfl⟩
  Sec.extend h ⟨Hom.id _,rfl⟩

def self (t : Val atPoint.{u}) := t.map.comp genericPoint

theorem self_over (t : Val atPoint.{u}) : pointed.comp (self t) = pointed :=
  congrArg (fun z => Hom.comp z genericPoint) t.lies

def plug (v : Val atPoint.{u}) : Hom pairCtx.obj pairCtx.obj :=
  Sec.extend (World.proj points) v

theorem generic_at (v : Val atPoint.{u}) : genericPoint.comp v.map = plug v := by
  apply Hom.ext; intro m n x
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl (Hom.at v.lies x))) rfl)

def endo (k : Val atLast.{u}) : Hom (total atPoint.name) (total atPoint.name) :=
  let a := atPoint.{u}.name
  let p := Inverse.proj a
  let r := Sec.extend p ⟨(Inverse.decode a).tag,(Inverse.decode a).comm⟩
  let y := k.map.comp r
  have h : pointed.comp y = a.comp p := congrArg (fun t => Hom.comp t r) k.lies
  Sec.extend p ⟨Inverse.raw.comp y,
    (congrArg (fun f => Hom.comp f y) (Sec.var generic tests.inclusion).lies).trans
      (congrArg tests.inclusion.comp h)⟩

def act (k : Val atLast.{u}) (x : Val atPoint.{u}) : Val atPoint := k.pull (Split.graph x)

theorem endo_output (k : Val atLast.{u}) (x : Val atPoint.{u}) :
    Pointed.output (endo k) x.map x.lies = (act k x).map := by
  let a := atPoint.{u}.name
  let r := Sec.extend (Inverse.proj a) ⟨(Inverse.decode a).tag,(Inverse.decode a).comm⟩
  have z : r.comp (Pointed.point a x.map x.lies) = Split.graph x :=
    Hom.ext fun w => Subtype.ext (Prod.ext rfl (Hom.at (Pointed.decode_point x.map x.lies) w))
  have t : Pointed.output (endo k) x.map x.lies =
      (Inverse.decode a).tag.comp (Pointed.point a (act k x).map (act k x).lies) := by
    apply congrArg (Inverse.decode a).tag.comp
    apply Hom.ext; intro m n w
    exact Subtype.ext (Prod.ext rfl (congrArg Inverse.raw.app (congrArg k.map.app (Hom.at z w))))
  exact t.trans (Pointed.decode_point _ _)

def left (t : Val atPoint.{u}) (k : Val atLast.{u}) : Val atPoint := t.pull (plug (act k arg))
def right (t : Val atPoint.{u}) (k : Val atLast.{u}) : Val atPoint := act k t
def square (t : Val atPoint.{u}) (k : Val atLast.{u}) : Fam pairCtx :=
  TypeOver.identity atPoint (left t k) (right t k)

/-- The maps k may depend on the code and on the first point. -/
theorem natural (t : Val atPoint.{u}) (k : Val atLast.{u}) :
    Nonempty (square t k).Value := by
  have e : (self t).comp arg.map = t.map := by
    change t.map.comp (genericPoint.comp arg.map) = _
    rw [generic_at]; rfl
  have l : (self t).comp (Pointed.output (endo k) arg.map arg.lies) = (left t k).map := by
    rw [endo_output]
    exact congrArg t.map.comp (generic_at (act k arg))
  have h := Pointed.natural (self t) (self_over t) (endo k) rfl arg.map arg.lies
  have r : Pointed.output (endo k) ((self t).comp arg.map)
      ((congrArg (fun z => Hom.comp z arg.map) (self_over t)).trans arg.lies) = (right t k).map := by
    generalize_proofs p
    revert p
    rw [e]
    intro p
    exact endo_output k t
  rw [l,r] at h
  obtain ⟨w⟩ := h
  exact path_of_deformation (A:=atPoint) (left t k) (right t k) w.toDeformation w.fixed
end CodesModel

end World
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved
