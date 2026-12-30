import FamilyTransfer.FinStar.Elements
import FamilyTransfer.Lifts.Substitution
import FamilyTransfer.NerveYoneda.Initial

/-!
# Lifts, endpoint evaluation and reindexing on the ordinary nerve

The computational statements below concern the lift obtained from the
inverse to the start map. They work over arbitrary bisimplicial parameters.
-/

namespace RSTT.Simplicial.Transfer.FinStar
open Double Geometric NerveYoneda Families Families.Covariant Families.LiftComparison

universe w r
variable {W : Double.{w}} {T : Double.{r}}
  {a b d : Nat} {n m k : Nat}

section General
variable (g : Hom (prod W intervalObject) C.object)
  (u : Sec underlying.π (g.comp (pinAt W 0)))

/-- First value of the entire lifted cylinder at a variable interval coordinate. -/
theorem lift_value (z : W.level n m) (e : Arrow n 1) :
    (covariant.lift (Elements.path g) u).run.app (z,e) =
      ⟨g.app (z,e), (unpack (Cylinder.vertical g z e 0)).act (Family.value u z)⟩ := by
  rw [Elements.lift_map]
  exact (Family.unpack (Family.lift g u) (z,e)).trans
    (congrArg (fun t => Sigma.mk (g.app (z,e)) t) (Family.lift_value g u z e))

theorem endpoint_value (z : W.level n m) :
    Family.value (covariant.transport (Elements.path g) u) z =
      (unpack (Cylinder.vertical g z (constAt 1) 0)).act (Family.value u z) :=
  Elements.value g u z

/-- The evaluator of the typed endpoint term on the lift agrees at every simplex. -/
theorem code_value {B : Ordinary.Base theory.bare a} {G : Profile b}
    (env : Env underlying.total W B G) (wf : WF B.cube B.faces) (z : W.level n m) :
    ((Certificate.code G wf 1).applyTo env
      (covariant.lift (Elements.path g) u).term.map).app z =
      ⟨g.app (z,constAt 1),
        (unpack (Cylinder.vertical g z (constAt 1) 0)).act (Family.value u z)⟩ := by
  rw [Strict.eval]
  exact lift_value g u z (constAt 1)

theorem reindex (j : Hom T W) :
    covariant.lift ((Elements.path g).pre j) (u.pull j) =
      (covariant.lift (Elements.path g) u).pull j ∧
    covariant.transport ((Elements.path g).pre j) (u.pull j) =
      (covariant.transport (Elements.path g) u).pull j :=
  ⟨covariant.natural _ _ j, covariant.pull _ _ j⟩

/-- The family may itself be reindexed along a map into the base nerve. -/
theorem base_change (k : Hom T C.object) {x y : Hom W T} (f : Directed x y)
    (v : Sec (Sec.drop underlying.π k) x) :
    covariant.transport (f.post k) ((Change.project underlying.π k).map v) =
      (Change.project underlying.π k).map ((covariant.pullback k).transport f v) :=
  covariant.pullback_transport f v

end General

/-- Constant base edge at an arbitrary parameter object. -/
def segment (W : Double) (f : Based a b) :
    Directed (constant (C := C) W a) (constant W b) where
  run := {
    app z := (Nerves.arrow C (pack f).mor).pull z.2
    nat _ _ _ := rfl }
  src := rfl
  tgt := rfl

def start (W : Double) (x : V a) : Sec underlying.π (constant W a) :=
  atElement (F := underlying) W x

theorem vertical_edge (f : Based a b) (z : W.level n m) (i : Fin (n+1)) :
    Cylinder.vertical (segment W f).run z (constAt 1) i = pack f := rfl

/-- The endpoint as a section over the entire parameter. -/
theorem endpoint (W : Double) (f : Based a b) (x : V a) :
    covariant.transport (segment W f) (start W x) = start W (f.act x) := by
  apply Sec.ext
  apply Hom.ext
  intro n m z
  exact lift_value (segment W f).run (start W x) z (constAt 1)

/-- The same equation obtained by running the closed endpoint term. -/
theorem evaluated_endpoint (W : Double) (f : Based a b) (x : V a) :
    (Certificate.code (B := Families.start) Families.nil .nil 1).applyTo
      (Families.empty underlying.total W)
      (covariant.lift (segment W f) (start W x)).term.map =
        (start W (f.act x)).map :=
  (Strict.eval (Families.empty underlying.total W) .nil covariant
    (segment W f) (start W x)).trans (congrArg Sec.map (endpoint W f x))

/-- Read a transported point by evaluating its section at a parameter vertex. -/
def move (f : Based a b) (x : V a) : V b :=
  Family.value (covariant.transport (segment unitParam.{0} f) (start _ x))
    (m := 0) (n := 0) (ULift.up ())

theorem move_eq (f : Based a b) (x : V a) : move f x = f.act x := by
  unfold move
  rw [endpoint]
  rfl

theorem move_id (x : V a) : move (.id a) x = x := move_eq _ _

theorem move_seq (f : Based a b) (g : Based b d) (x : V a) :
    move (f.seq g) x = move g (move f x) := by
  rw [move_eq, move_eq, move_eq]
  rfl

theorem vertical_identity (W : Double) (x : V a) :
    covariant.transport (Directed.refl (constant (C := C) W a)) (start W x) =
      covariant.transport (segment W (.id a)) (start W x) :=
  (covariant.identity _).trans (endpoint W (.id a) x).symm

/-- The Segal composite also transports to the same element. -/
theorem vertical_composite (W : Double) (f : Based a b) (g : Based b d) (x : V a) :
    covariant.transport
        (Vertical.compose (segment W f) (segment W g) C.rs55Inverse) (start W x) =
      covariant.transport (segment W (f.seq g)) (start W x) := by
  rw [Strict.compose, endpoint, endpoint, endpoint]
  rfl

end RSTT.Simplicial.Transfer.FinStar
