import ReedyModel.Parameter.Binder
import ReedyModel.Parameter.Spine

/-!
# The five arguments of the Segal condition represent the inner horn

This is an isomorphism of presheaves. The three vertices and two edges
are recovered at every generalized element, including an empty base.
-/
namespace RSTT.Simplicial.Split.Parameter.Pasting
open Transfer Double Families Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
universe u
noncomputable section

variable {W V E : Double.{u}} (h : IsReedyFibrant (obj E))

namespace Edge
variable (x y : Hom W E)

def type := ext h endIn (ends x y)

abbrev down := (type h x y).projection

def read (q : Hom V (type h x y).total) : Path V E := openAt h endIn (ends x y) q

theorem fromPoint (q : Hom V (type h x y).total) :
    src (read h x y q) = x.comp ((down h x y).comp q) :=
  ((endpoints _ _ _ _).mp (wall h endIn (ends x y) q)).1

theorem toPoint (q : Hom V (type h x y).total) :
    tgt (read h x y q) = y.comp ((down h x y).comp q) :=
  ((endpoints _ _ _ _).mp (wall h endIn (ends x y) q)).2

variable (g : Hom V W) (f : Path V E)
  (a : src f = x.comp g) (b : tgt f = y.comp g)

def make : Hom V (type h x y).total :=
  fill h endIn (ends x y) g f ((endpoints _ _ _ _).mpr ⟨a,b⟩)

theorem computes : read h x y (make h x y g f a b) = f :=
  fill_open h _ _ _ _ _

end Edge

namespace HornData
def first := objType h terminal.{u}
def second := objType h (first h).total
def third := objType h (second h).total
abbrev vertices := (third h).total
def x := (element h terminal).comp ((second h).projection.comp (third h).projection)
def y := (element h (first h).total).comp (third h).projection
def z := element h (second h).total
def xy := Edge.type h (x h) (y h)
abbrev dropF := (xy h).projection
def yz := Edge.type h ((y h).comp (dropF h)) ((z h).comp (dropF h))
abbrev span := (yz h).total
abbrev dropG := (yz h).projection
abbrev forgetEdges := (dropF h).comp (dropG h)
abbrev source := (x h).comp (forgetEdges h)
abbrev target := (z h).comp (forgetEdges h)

def spine (q : Hom W (span h)) : Spine W E :=
  ⟨Edge.read h (x h) (y h) ((dropG h).comp q),Edge.read h _ _ q,
    (Edge.toPoint h _ _ _).trans (Edge.fromPoint h _ _ q).symm⟩

theorem left (q : Hom W (span h)) : src (spine h q).f = (source h).comp q :=
  Edge.fromPoint h _ _ _

theorem right (q : Hom W (span h)) : tgt (spine h q).g = (target h).comp q :=
  Edge.toPoint h _ _ _

theorem middle (q : Hom W (span h)) :
    tgt (spine h q).f = (y h).comp ((forgetEdges h).comp q) :=
  Edge.toPoint h _ _ _

theorem vertex_ext {u v : Hom W (vertices h)}
    (hx : (x h).comp u = (x h).comp v) (hy : (y h).comp u = (y h).comp v)
    (hz : (z h).comp u = (z h).comp v) : u = v := by
  apply Hom.ext
  intro m n a
  exact Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext (Subtype.ext (Prod.ext
       (Subsingleton.elim (α := PUnit.{u+1}) _ _) (Hom.at hx a))) (Hom.at hy a))) (Hom.at hz a))

theorem injective {u v : Hom W (span h)} (e : spine h u = spine h v) : u = v := by
  have a := congrArg Spine.f e
  have b := congrArg Spine.g e
  have xx := (left h u).symm.trans ((congrArg src a).trans (left h v))
  have yy := (middle h u).symm.trans ((congrArg tgt a).trans (middle h v))
  have zz := (right h u).symm.trans ((congrArg tgt b).trans (right h v))
  exact inject h endIn _ (inject h endIn _ (vertex_ext h xx yy zz) a) b

def triple (s : Spine W E) : Hom W (vertices h) :=
  assign h (assign h (assign h (Split.forget _) (src s.f)) (tgt s.f)) (tgt s.g)

def lower (s : Spine W E) : Hom W (xy h).total :=
  Edge.make h (x h) (y h) (triple h s) s.f rfl rfl

def realize (s : Spine W E) : Hom W (span h) :=
  Edge.make h ((y h).comp (dropF h)) ((z h).comp (dropF h)) (lower h s) s.g s.mid.symm rfl

theorem spine_realize (s : Spine W E) : spine h (realize h s) = s :=
  Spine.ext (Edge.computes h (x h) (y h) (triple h s) s.f rfl rfl)
    (Edge.computes h _ _ (lower h s) s.g s.mid.symm rfl)

abbrev universal := spine h (.id _)
def toHorn : Hom (span h) (Double.power Horn E) := curry (universal h).elbow

theorem toHorn_at (q : Hom W (span h)) :
    uncurry ((toHorn h).comp q) = (spine h q).elbow :=
  (congrArg (fun f => Hom.comp f (over q Horn)) (uncurry_curry (universal h).elbow)).trans
    ((universal h).elbow_pull q).symm

def asHorn : Double.Equiv (span h) (Double.power Horn E) where
  hom := toHorn h
  inv := realize h (Spine.read (uncurry (.id _)))
  left := by
    have e : (realize h (Spine.read (uncurry (.id _)))).comp (toHorn h) = .id _ := by
      apply injective
      let s := Spine.read (uncurry (Hom.id (Double.power Horn E)))
      have p := congrArg (fun b => Spine.pull b (toHorn h)) (spine_realize h s)
      exact p.trans ((congrArg Spine.read (uncurry_curry (universal h).elbow)).trans
        (universal h).read_elbow)
    exact fun {_ _} z => Hom.at e z
  right := by
    let s := Spine.read (uncurry (Hom.id (Double.power Horn E)))
    have e : (toHorn h).comp (realize h s) = .id _ := by
      apply uncurry_inj
      exact (toHorn_at h _).trans ((congrArg Spine.elbow (spine_realize h s)).trans
        (Spine.elbow_read _))
    exact fun {_ _} z => Hom.at e z

end HornData
end
end RSTT.Simplicial.Split.Parameter.Pasting
