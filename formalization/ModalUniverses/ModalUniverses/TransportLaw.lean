import ModalUniverses.Transfer

/-! Compute the chosen transport of directed univalence on typed
lines. The choice is universal, so its action is strictly stable
under reindexing. Agreement with a specified lift is by a path. -/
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
namespace Reading
variable {th : ModalTheory} {g : Raw} {ρ : Nat → Value.{u+1}} {G : World.{u+1}}
    {D : Scope th g} (r : Reading ρ D G)
variable {a b : Code D} (l : Line a b)

theorem endpoints : Action.endpoints.comp (r.trace l) = pair (r.name a) (r.name b) :=
  Hom.ext fun z => Prod.ext (Hom.at (r.boundary l).1 z) (Hom.at (r.boundary l).2 z)

def arrow : Val (edges.pull (pair (r.name a) (r.name b))) := ⟨r.trace l,r.endpoints l⟩

/-- Both comparison and classification live over the original pair. -/
def function : Val (functions.pull (pair (r.name a) (r.name b))) :=
  ⟨Action.arrToFun.comp (r.trace l),congrArg Action.codes.comp (r.endpoints l)⟩

theorem function_eq :
    actOnPoints.pull (Sec.extend (pair (r.name a) (r.name b)) (r.arrow l)) = r.function l := rfl

variable {W : Double.{u+1}} (q : Hom W G.obj) (x : Sec pointed ((r.name a).comp q))

def input : Hom W Action.initialData :=
  Sec.extend ((r.trace l).comp q) ⟨x.map,x.lies.trans
    (congrArg (fun f => Hom.comp f q) (r.boundary l).1.symm)⟩

def carry : Sec pointed ((r.name b).comp q) :=
  ⟨Action.value.map.comp (r.input l q x),
    (congrArg (fun f => Hom.comp f (r.input l q x)) Action.value.lies).trans
      (congrArg (fun f => Hom.comp f q) (r.boundary l).2)⟩

theorem carry_pull {V : Double.{u+1}} (p : Hom V W) :
    (r.carry l q x).pull p = r.carry l (q.comp p) (x.pull p) := rfl

/-- Read the actual function produced by the arrow-to-function term
on the classified argument. This evaluates to the carried point
encoded in the ordinary display. -/
theorem evaluate :
    (Maps.read Action.arrToFun.{u}).map.comp
      ((Codes.Change.pack inclusionSquare Action.start).comp (r.input l q x)) =
    (inclusionSquare.encode (r.carry l q x)).map := by
  exact congrArg (fun f => Hom.comp f (r.input l q x)) Action.evaluate

theorem function_at :
    (Maps.read (r.function l).map).map.comp
        (Sec.extend q (inclusionSquare.encode (a:=(Action.start.comp (r.trace l)).comp q)
          ⟨x.map,x.lies.trans (congrArg (fun f => Hom.comp f q) (r.boundary l).1.symm)⟩)) =
      (inclusionSquare.encode (r.carry l q x)).map :=
  r.evaluate l q x

theorem compute (v : Val (r.decoded a)) (y : Val (r.decoded b))
    {w : Hom G.obj (Transport.Lines Marked.{u})}
    (p : (postAt intervalObject pointed).comp w = r.trace l)
    (s : (atEnd _ 0).comp w = v.map) (e : (atEnd _ 1).comp w = y.map) :
    Nonempty (TypeOver.identity (r.decoded b) (r.carry l (.id _) v) y).Value := by
  let i := r.input l (Hom.id _) v
  have h : (postAt intervalObject pointed).comp (Action.chosen.comp i) = r.trace l :=
    congrArg (fun f => Hom.comp f i) Action.over
  have d : (atEnd _ 0).comp (Action.chosen.comp i) = v.map :=
    congrArg (fun f => Hom.comp f i) Action.starts
  have c := Pointed.compare h p (d.trans s.symm)
  rw [(r.boundary l).2,e] at c
  obtain ⟨z⟩ := c
  exact path_of_deformation (A:=r.decoded b) _ _ z.toDeformation z.fixed

theorem compute_lift {v : Pt a} {y : Pt b} (w : Directed.Lift l v y) :
    Nonempty (TypeOver.identity (r.decoded b) (r.carry l (.id _) (r.point v)) (r.point y)).Value := by
  obtain ⟨_,p,s,e⟩ := r.lift w
  exact r.compute l _ _ p s e

/-- The argument can be any semantic section, even one without a raw name. -/
theorem beta (k : Directed.Map a b) (v : Val (r.decoded a)) :
    Nonempty (TypeOver.identity (r.decoded b) (r.carry (.glue k) (.id _) v)
      ((r.field k).pull (Split.graph v))).Value := by
  obtain ⟨_,p,s,e⟩ := Pointed.realizing (r.asMap k) (r.asMap_over k) v.map v.lies
  exact r.compute (.glue k) v _ p s (e.trans (r.output_value k v))

end Reading
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel
