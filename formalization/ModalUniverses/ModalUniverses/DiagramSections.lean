import ModalUniverses.DiagramSound
import ModalSpaces.Relative

/-! The object of dependent functions over an arbitrary shape C.
A W-point is a single section in context W × C. Abstraction of a
relative path keeps the vertical parameter separate from C. -/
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
namespace Sections
variable {B E F C W Z : Double.{u}} {q : Hom E B} {r : Hom F B} {a : Hom C B}

def name (a : Hom C B) := curry (a.comp (snd Families.one C))
abbrev obj (q : Hom E B) (a : Hom C B) := Sec.context (postAt C q) (name a)
abbrev At (q : Hom E B) (a : Hom C B) (W : Double.{u}) := Sec q (a.comp (snd W C))

theorem name_at (a : Hom C B) (W : Double.{u}) :
    curry (a.comp (snd W C)) = (name a).comp (Families.unique W) :=
  curry_pre _ (a.comp (snd Families.one C))

def bind (s : At q a W) : Hom W (obj q a) :=
  Sec.extend (Families.unique W) ⟨curry s.map,
    (congrArg curry s.lies).trans (name_at a W)⟩

def body (t : Hom W (obj q a)) : At q a W :=
  ⟨uncurry ((Sec.var (postAt C q) (name a)).map.comp t),by
    have h := ((Sec.var (postAt C q) (name a)).pull t).lies
    have e : ((Sec.drop (postAt C q) (name a)).comp t) = Families.unique W :=
      Families.terminal _ _
    exact (congrArg uncurry (h.trans ((congrArg (name a).comp e).trans
      (name_at a W).symm))).trans (uncurry_curry _)⟩

theorem beta (s : At q a W) : body (bind s) = s := Sec.ext (uncurry_curry s.map)
theorem eta (t : Hom W (obj q a)) : bind (body t) = t :=
  Hom.ext fun z => Subtype.ext (Prod.ext rfl
    (Hom.at (curry_uncurry ((Sec.var (postAt C q) (name a)).map.comp t)) z))

theorem body_pull (t : Hom W (obj q a)) (p : Hom Z W) :
    body (t.comp p) = (body t).pull (over p C) := rfl

theorem ext {s t : Hom W (obj q a)} (e : (body s).map = (body t).map) : s = t :=
  (eta s).symm.trans ((congrArg bind (Sec.ext e)).trans (eta t))

def map (a : Hom C B) (f : Hom E F) (h : r.comp f = q) :
    Hom (obj q a) (obj r a) :=
  let s := body (.id (obj q a))
  bind ⟨f.comp s.map,(congrArg (fun t => Hom.comp t s.map) h).trans s.lies⟩

theorem compute (f : Hom E F) (h : r.comp f = q) (t : Hom W (obj q a)) :
    (body ((map a f h).comp t)).map = f.comp (body t).map :=
  congrArg (fun z => Hom.comp (Sec.map z) (over t C)) (beta (q:=r) (a:=a)
    ⟨f.comp (body (.id (obj q a))).map,
     (congrArg (fun s => Hom.comp s (body (.id (obj q a))).map) h).trans
      (body (.id (obj q a))).lies⟩)

def exchange (W C : Double.{u}) :
    Hom (prod (prod W Vertical.interval) C) (prod (prod W C) Vertical.interval) :=
  ⟨fun z => ((z.1.1,z.2),z.1.2), fun _ _ _ => rfl⟩

def abstractPath {s t : Hom W (obj q a)}
    (d : Deformation (body s).map (body t).map)
    (e : q.comp d.run = (a.comp (snd W C)).comp (fst _ Vertical.interval)) :
    Deformation s t := by
  let z : At q a (prod W Vertical.interval) :=
    ⟨d.run.comp (exchange W C),congrArg (fun m => Hom.comp m (exchange W C)) e⟩
  refine ⟨bind z,ext ?_,ext ?_⟩
  · exact (congrArg (fun u => Hom.comp (Sec.map u) (over (V.endpoint W 0) C))
      (beta z)).trans d.start
  · exact (congrArg (fun u => Hom.comp (Sec.map u) (over (V.endpoint W 1) C))
      (beta z)).trans d.finish

open RSTT.Simplicial.DirectedUniverse.Modal
def roundtrip (a : Hom C B) (f : Hom E F) (h : r.comp f = q)
    (g : Hom F E) (k : q.comp g = r)
    (d : Modal.Relative.Over q (g.comp f) (.id _)) :
    Deformation ((map a g k).comp (map a f h)) (.id _) := by
  let t := body (.id (obj q a))
  let p := d.pull t.map
  have e : (body ((map a g k).comp (map a f h))).map = (g.comp f).comp t.map :=
    (compute g k _).trans (congrArg g.comp (compute f h (.id _)))
  refine abstractPath ⟨p.run,p.start.trans e.symm,p.finish⟩ (p.fixed.trans ?_)
  have o : q.comp ((g.comp f).comp t.map) = a.comp (snd _ C) :=
    (congrArg (fun z => Hom.comp z (f.comp t.map)) k).trans
      ((congrArg (fun z => Hom.comp z t.map) h).trans t.lies)
  exact congrArg (fun z => Hom.comp z (fst _ Vertical.interval)) o

end Sections
end Diagrams
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel
