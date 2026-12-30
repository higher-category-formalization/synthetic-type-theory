import ModalUniverses.WellFormed
import ModalUniverses.Uniform
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations

/-! Directed shapes over the explicit-substitution calculus. A code is
presented by a substitution into the generic context of space codes.
This lets the same construction work at a variable and at a compound
code, without a choice of a normal form for substitutions. -/
namespace RSTT.ModalSTT.Directed
open Universe Derives

def I := Raw.atom 8
def vertex (i : Fin 2) := Raw.atom (9 + i.val)
def cyl (g : Raw) := Raw.ext g (.codes g I)
def face (g : Raw) (i : Fin 2) :=
  Raw.graph g (.codes g I) (.term g .empty (.terminal g) I (vertex i))

inductive WithI (th : ModalTheory) : ModalTheory where
| prior {j} : th j → WithI th j
| interval : WithI th (.t .empty I)
| endpt (i) : WithI th (.m .empty I (vertex i))

structure Scope (th : ModalTheory) (g : Raw) : Prop where
  c : Derives th (.c g)
  s : Derives th (.t .empty S)
  p : Derives th (.t base Points)
  i : Derives th (.t .empty I)
  ends : ∀ j, Derives th (.m .empty I (vertex j))

variable {th : ModalTheory} {g : Raw} {D : Scope th g}

theorem Scope.b (d : Scope th g) : Derives th (.c base) := .ext .empty d.s
theorem Scope.cylinder (d : Scope th g) : Derives th (.c (cyl g)) :=
  .ext d.c (.codes d.c d.i)
theorem Scope.pin (d : Scope th g) (j) : Derives th (.s g (cyl g) (face g j)) :=
  .graph d.c (.codes d.c d.i) (.term d.c .empty (.terminal d.c) d.i (d.ends j))

structure Code (d : Scope th g) where
  sub : Raw
  typed : Derives th (.s g base sub)

def named (d : Scope th g) {a} (h : Derives th (.m g (.codes g S) a)) : Code d :=
  ⟨_,.atCode d.c d.s h⟩

def Code.el (a : Code D) := Raw.pull g base a.sub Points
theorem Code.type (a : Code D) : Derives th (.t g a.el) := .pull D.c D.b a.typed D.p
structure Pt (a : Code D) where
  val : Raw
  typed : Derives th (.m g a.el val)

def target (a b : Code D) := Raw.pull (.ext g a.el) g (.drop g a.el) b.el
structure Map (a b : Code D) where
  body : Raw
  typed : Derives th (.m (.ext g a.el) (target a b) body)

variable {a b : Code D}

def Map.app (k : Map a b) (x : Pt a) : Pt b where
  val := .term g (.ext g a.el) (.graph g a.el x.val) (target a b) k.body
  typed := by
    have n := ext D.c a.type
    have h := graph D.c a.type x.typed
    have t := pull n D.c (drop D.c a.type) b.type
    have e := pullComp D.c n h D.c (drop D.c a.type) b.type
    have z := congr .compose [g,.ext g a.el,g] [.drop g a.el] (graphPair D.c a.type x.typed)
    have p := z.trans (dropPair D.c D.c (.id D.c) a.type
      (convM x.typed (.refl _) (pullId D.c a.type).symm (.refl _)))
    have q := e.trans ((congr .pull [g,g] [b.el] p).trans (pullId D.c b.type))
    exact convM (term D.c n h t k.typed) (.refl _) q (.refl _)

/-- Lines may come from the ordinary interval binder, or from the
inverse direction of directed univalence. Both have fixed endpoints. -/
inductive Line (a b : Code D) where
| bind (l : Raw) (t : Derives th (.s (cyl g) base l))
    (start : Derives th (.eq (.compose g (cyl g) base (face g 0) l) a.sub))
    (finish : Derives th (.eq (.compose g (cyl g) base (face g 1) l) b.sub))
| glue (k : Map a b)

end RSTT.ModalSTT.Directed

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
open _root_.Opposite HigherToposTheory SSet
open scoped _root_.Simplicial

abbrev shape := dataOf (H.{u} (standard 1))

theorem shape_fibrant : IsReedyFibrant (Reedy.obj shape.{u}) := by
  let B := Reedy.space.{u} (standard 1)
  change IsReedyFibrant (verticallyDiscrete.obj B)
  intro n
  exact fibration_of_const (A := B.obj (op ⦋n⦌)) (B := (∂Δ[n] : SSet.{u}) ⟶ B)
    (matchingMap (verticallyDiscrete.obj B) n)

def intervalType : Fam empty.{u} := closed shape shape_fibrant
def endTerm (i : Fin 2) : Val intervalType.{u} :=
  ⟨⟨fun _ => ⟨constAt i⟩, fun _ _ _ => rfl⟩,rfl⟩

def cylinder (G : World.{u}) := G.extend (intervalType.pull (terminalMap G.obj))
def insertI (G : World.{u}) : Hom (prod G.obj intervalObject) (cylinder G).obj :=
  Sec.extend (fst _ _) ⟨⟨fun z => ⟨z.2⟩,fun _ _ _ => rfl⟩,rfl⟩

theorem insert_face (G : World.{u}) (i : Fin 2) :
    (insertI G).comp (pinAt G.obj i) = Split.graph ((endTerm i).pull (terminalMap G.obj)) := rfl

end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel
