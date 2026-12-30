import TinyInterval.Reflection
import TinyInterval.Labels
import TinyInterval.Ordered

/-! Recovery of a monotone cube from a compatible family on the chain sieve. -/

universe u v

namespace TinyInterval.Reflection

open Cell Ordered

namespace OrderProbe

variable {P Q : Cell}

/-- Keep the full vertical simplex of the original cell when taking a vertex. -/
abbrev base (P : Cell) : Cell := ⟨0,P.degree⟩

def vertex (P : Cell) (x : Vertex P.dim) : Hom (base P) P :=
  ⟨fun _ => x, id, fun _ => Below.refl x, fun e => e⟩

def lower (f : Hom Q P) : Hom (base Q) (base P) :=
  ⟨fun _ => (), f.simplex, fun _ => trivial, f.simplex_mono⟩

theorem vertex_natural (f : Hom Q P) (x : Vertex Q.dim) :
    vertex Q x ≫ f = lower f ≫ vertex P (f.cube x) := rfl

/-- Every comparable pair is the image of the endpoints of one cube. -/
def segment (P : Cell) {x y : Vertex P.dim} (h : Below x y) :
    Hom (base P).next P where
  cube z := if z.2 then y else x
  simplex := id
  simplex_mono e := e
  cube_mono {a b} e := by
    rcases a with ⟨_,i⟩
    rcases b with ⟨_,j⟩
    cases i <;> cases j
    · exact Below.refl x
    · exact h
    · exact (Bool.false_ne_true (e.2 rfl)).elim
    · exact Below.refl y

def point (P : Cell) (x : Vertex P.dim) : (sieve P).obj (base P) :=
  ⟨vertex P x,Probe.small _ (Nat.zero_le _)⟩

/-- Restricting first to a probe and then to a vertex also restricts
the vertical simplex by the original simplex component of the probe. -/
theorem at_vertex {X : Space.{u}} (t : Map (sieve P) X) (f : (sieve P).obj Q)
    (x : Vertex Q.dim) :
    X.res (vertex Q x) (t.app Q f) =
      X.res (lower f.val) (t.app (base P) (point P (f.val.cube x))) := by
  rw [← t.natural, ← t.natural]
  exact congrArg (t.app _) (Subtype.ext (vertex_natural f.val x))

variable {α : Type u} [LE α]

def value (t : Map (sieve P) (nerve α)) (x : Vertex P.dim) : α :=
  (t.app (base P) (point P x)).val ()

/-- The comparison in α is read off from the two ends of a genuine
segment in the sieve. No ordering of unrelated vertices is needed. -/
def assemble (t : Map (sieve P) (nerve α)) : Cube α P where
  val := value t
  mono {x y} e := by
    let f : (sieve P).obj (base P).next := ⟨segment P e, Probe.small _ (Nat.le_refl 1)⟩
    let l := t.app _ f
    have lo : l.val ((),false) = value t x :=
      congrArg (fun c : Cube α (base P) => c.val ()) (at_vertex t f ((),false))
    have hi : l.val ((),true) = value t y :=
      congrArg (fun c : Cube α (base P) => c.val ()) (at_vertex t f ((),true))
    rw [← lo, ← hi]
    exact l.step ()

theorem restrict_assemble (t : Map (sieve P) (nerve α)) :
    (unitPlus (nerve α)).app P (assemble t) = t := by
  apply Map.ext
  intro Q f
  apply Cube.ext
  intro x
  exact congrArg (fun c : Cube α (base Q) => c.val ()) (at_vertex t f x).symm

theorem assemble_restrict (z : Cube α P) :
    assemble ((unitPlus (nerve α)).app P z) = z := rfl

/-- Assembly is compatible with arbitrary substitutions of both coordinates. -/
theorem assemble_res (t : Map (sieve P) (nerve α)) (f : Hom Q P) :
    assemble (t.comp (post f)) = (assemble t).pull f := by
  have h := (unitPlus (nerve α)).natural f (assemble t)
  rw [restrict_assemble] at h
  exact (congrArg (assemble (P := Q)) h.symm).trans (assemble_restrict _)

/-- The comparison uses the actual action on tuples of the map of nerves. -/
theorem assemble_map {β : Type v} [LE β] (k : Map (nerve α) (nerve β))
    (t : Map (sieve P) (nerve α)) :
    assemble (k.comp t) = k.app P (assemble t) := by
  have e : k.comp t = (unitPlus (nerve β)).app P (k.app P (assemble t)) := by
    apply Map.ext
    intro Q f
    have h := congrArg (fun m => Map.app m Q f) (restrict_assemble t)
    exact (congrArg (k.app Q) h.symm).trans (k.natural f.val _)
  exact (congrArg (assemble (P := P)) e).trans (assemble_restrict _)

end OrderProbe

open OrderProbe

/-- Every cubical nerve of a poset is local. The proof only uses the
binary relation defining the monotonicity condition. -/
theorem local_nerve (α : Type u) [LE α] : Local (nerve α) := by
  intro P t
  refine ⟨assemble t,restrict_assemble t,?_⟩
  rintro z rfl
  exact (assemble_restrict z).symm

private theorem local_retract {X : Space.{u}} {Y : Space.{v}}
    (i : Map X Y) (r : Map Y X) (e : r.comp i = Map.ident X) (h : Local Y) : Local X := by
  intro P t
  obtain ⟨z,hz,u⟩ := h P (i.comp t)
  have left (Q : Cell) (x : X.obj Q) : r.app Q (i.app Q x) = x :=
    congrArg (fun f => Map.app f Q x) e
  refine ⟨r.app P z,Map.ext ?_,?_⟩
  · intro Q f
    exact (r.natural f.val z).symm.trans ((congrArg (r.app Q)
      (congrArg (fun m => Map.app m Q f) hz)).trans (left _ _))
  · rintro y rfl
    have a := u (i.app P y) (Map.ext fun Q f => (i.natural f.val y).symm)
    exact (left _ _).symm.trans (congrArg (r.app P) a)

/-- The interval is the cubical nerve of the two-element chain.
The Boolean order in Lean is implication between the tests for true. -/
def toChain : Map interval (nerve Bool) where
  app _ c := ⟨c.val,c.mono⟩
  natural _ _ := rfl

def fromChain : Map (nerve Bool) interval where
  app _ c := ⟨c.val,c.mono⟩
  natural _ _ := rfl

theorem interval_roundtrip : fromChain.comp toChain = Map.ident interval := rfl
theorem chain_roundtrip : toChain.comp fromChain = Map.ident (nerve Bool) := rfl


theorem local_interval : Local interval :=
  local_retract toChain fromChain interval_roundtrip (local_nerve Bool)

section Cubes

local instance (n : Nat) : LE (Vertex n) := ⟨Below⟩

/-- In particular every represented cube at vertical degree zero is
local, including the square with its two incomparable vertices. -/
theorem local_cube (n : Nat) : Local (represent ⟨n,0⟩) := by
  let i : Map (represent ⟨n,0⟩) (nerve (Vertex n)) :=
    ⟨fun _ f => ⟨f.cube,f.cube_mono⟩,fun _ _ => rfl⟩
  let r : Map (nerve (Vertex n)) (represent ⟨n,0⟩) :=
    ⟨fun _ c => ⟨c.val,fun _ => 0,c.mono,fun _ => Nat.le_refl _⟩,fun _ _ => rfl⟩
  apply local_retract i r _ (local_nerve _)
  apply Map.ext
  intro P f
  apply Hom.ext
  · intro x
    rfl
  · intro j
    apply Fin.ext
    exact (Nat.lt_one_iff.mp (f.simplex j).isLt).symm

end Cubes

/-- A test with vertical variation. Recovery retains the entire labeling
at each vertex of the vertical simplex, even after a change of degree. -/
theorem local_labels (α : Type u) : Local (labels α) := by
  intro P t
  let z : (labels α).obj P := fun x => t.app (base P) (point P x) ()
  refine ⟨z, Map.ext ?_, ?_⟩
  · intro Q f
    funext x
    exact congrArg (fun l => l ()) (at_vertex t f x).symm
  · rintro y rfl
    rfl

end TinyInterval.Reflection
