import ModalCodes.Twist

/-!
# A flat parameter calculation for horizontal simplices

Retaining horizontal degree zero gives a presheaf constant in the
horizontal direction. We work in the presheaf category. Each comparison
retains all vertical simplices and their operators.
-/
namespace RSTT.Simplicial.DirectedUniverse.Modal.OpenCodes
open Transfer Transfer.Double
open RSTT.Simplicial.DirectedUniverse.Modal.Opposite
universe u v w
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

namespace Geometry

variable {m n k : Nat} {X : Double.{u}} {Y : Double.{v}}

def atLevel (m : Nat) (X : Double.{u}) : Double.{u} where
  level _ n := X.level m n
  pull _ b := X.pull (.id m) b
  id z := X.id z
  comp _ b _ d z := X.comp _ b _ d z

abbrev flat (X : Double.{u}) := atLevel 0 X

def flatMap (f : Hom X Y) : Hom (flat X) (flat Y) :=
  ⟨f.app,fun _ j => f.nat (.id 0) j⟩

private def collapse (m : Nat) : Transfer.Arrow m 0 := ⟨fun _ => 0, fun _ => Fin.le_refl 0⟩

private theorem only (i : Transfer.Arrow m 0) : i = collapse m :=
  Transfer.Arrow.ext fun _ => (show ∀ i j : Fin 1, i = j by decide) _ _

def forget (X : Double.{u}) : Hom (flat X) X where
  app {m n} := X.pull (collapse m) (.id n)
  nat := by
    intro k j m n a b z
    change X.pull _ _ (X.pull (.id 0) b z) = X.pull a b (X.pull (collapse m) _ z)
    rw [X.comp, X.comp]
    rfl

theorem idempotent (X : Double.{u}) : flatMap (forget X) = forget (flat X) := by
  apply Hom.ext
  intro m n z
  change X.pull (collapse 0) (.id n) z = X.pull (.id 0) (.id n) z
  rw [← only (.id 0)]

def flat_op (X : Double.{u}) : Double.Equiv (flat (op X)) (flat X) where
  hom := ⟨fun z => z, by
    intro k j m n a b z
    change X.pull (rev (.id 0)) b z = X.pull (.id 0) b z
    rw [rev_id]⟩
  inv := ⟨fun z => z, by
    intro k j m n a b z
    change X.pull (.id 0) b z = X.pull (rev (.id 0)) b z
    rw [rev_id]⟩
  left _ := rfl
  right _ := rfl

def op_flat (X : Double.{u}) : Double.Equiv (op (flat X)) (flat X) :=
  ⟨⟨fun z => z,fun _ _ _ => rfl⟩,⟨fun z => z,fun _ _ _ => rfl⟩,
    fun _ => rfl,fun _ => rfl⟩

theorem constant_op (X : Double.{u}) :
    (forget (op X)).comp (flat_op X).inv = (flip (forget X)).comp (op_flat X).inv := by
  apply Hom.ext
  intro m n z
  change X.pull (rev (collapse m)) _ z = X.pull (collapse m) _ z
  rw [only (rev _)]

abbrev simplex (n : Nat) := horiz (standard n)
abbrev maps (m : Nat) (X : Double.{u}) := flat (Double.power (simplex m) X)

def start (m n : Nat) : (prod (rectangle 0 n) (simplex m)).level m n :=
  ((collapse m,.id n),.id m)

def spread (z : X.level m n) : Hom (prod (rectangle 0 n) (simplex m)) X where
  app w := X.pull w.2 w.1.2 z
  nat a b w := (X.comp w.2 w.1.2 a b z).symm

def evaluate (m : Nat) (X : Double.{u}) : Double.Equiv (maps m X) (atLevel m X) where
  hom := ⟨fun {k n} f => f.app (start m n), by
    intro k j i n a b f
    exact f.nat (.id m) b (start m n)⟩
  inv := ⟨fun z => spread (m := m) (X := X) z, by
    intro k j i n a b z
    apply Hom.ext
    intro p q w
    exact X.comp (.id m) b w.2 w.1.2 z⟩
  left {k n} f := by
    apply Hom.ext
    intro i j w
    refine Eq.trans (f.nat w.2 w.1.2 (start m n)).symm ?_
    exact congrArg f.app (Prod.ext (Prod.ext (only w.1.1).symm rfl) rfl)
  right z := X.id z

def reindex (m : Nat) (X : Double.{u}) :
    Double.Equiv (atLevel (dim m) X) (atLevel m (tw X)) where
  hom := ⟨fun z => z, by
    intro k j i n a b z
    change X.pull (.id (dim m)) b z = X.pull (Q (.id m)) b z
    rw [Q_id]⟩
  inv := ⟨fun z => z, by
    intro k j i n a b z
    change X.pull (Q (.id m)) b z = X.pull (.id (dim m)) b z
    rw [Q_id]⟩
  left _ := rfl
  right _ := rfl

def compare (m : Nat) (X : Double.{u}) :
    Double.Equiv (maps (dim m) X) (maps m (tw X)) :=
  let e := evaluate m (tw X)
  ((evaluate (dim m) X).trans (reindex m X)).trans ⟨e.inv, e.hom, e.right, e.left⟩

def simplexMap (a : Transfer.Arrow m n) : Hom (simplex m) (simplex n) :=
  ⟨fun z => a.comp z, fun _ _ _ => rfl⟩

/-- The image of the identity Q-simplex. -/
def η (m : Nat) : Hom (simplex m) (tw (simplex (dim m))) :=
  ⟨fun z => Q z, fun a _ z => Q_comp z a⟩

theorem η_natural (a : Transfer.Arrow m n) :
    (η n).comp (simplexMap a) = (act (simplexMap (Q a))).comp (η m) :=
  Hom.ext fun z => Q_comp a z

/-- The same formula keeps the parameter in every vertical degree. -/
def insert (m n : Nat) : Hom (prod (rectangle 0 n) (simplex m))
    (tw (prod (rectangle 0 n) (simplex (dim m)))) where
  app z := ((collapse _, z.1.2), Q z.2)
  nat a _ z := Prod.ext rfl (Q_comp z.2 a)

theorem formula (k : Nat) (f : Hom (prod (rectangle 0 n) (simplex (dim m))) X) :
    (compare m X).hom.app (m := k) (n := n) f = (act f).comp (insert m n) := by
  apply Hom.ext
  intro i j w
  exact (f.nat (Q w.2) w.1.2 (start (dim m) n)).symm

def pre (a : Transfer.Arrow m n) (X : Double.{u}) : Hom (maps n X) (maps m X) :=
  flatMap (Double.restrict (simplexMap a) X)

theorem compare_pre (a : Transfer.Arrow m n) (X : Double.{u}) :
    (compare m X).hom.comp (pre (Q a) X) =
      (pre a (tw X)).comp (compare n X).hom := by
  apply Hom.ext
  intro k j f
  change (compare m X).hom.app (m := k) (n := j) _ =
    ((compare n X).hom.app (m := k) (n := j) f).comp
      (tensor (.id (rectangle 0 j)) (simplexMap a))
  rw [formula, formula]
  apply Hom.ext
  intro i h w
  exact congrArg f.app (Prod.ext rfl (Q_comp a w.2).symm)

def post (m : Nat) (g : Hom X Y) : Hom (maps m X) (maps m Y) :=
  ⟨fun f => g.comp f, fun _ _ _ => rfl⟩

theorem compare_post (m : Nat) (g : Hom X Y) :
    (compare m Y).hom.comp (post (dim m) g) =
      (post m (act g)).comp (compare m X).hom := by
  apply Hom.ext
  intro k n f
  change (compare m Y).hom.app (m := k) (n := n) (g.comp f) =
    (act g).comp ((compare m X).hom.app (m := k) (n := n) f)
  rw [formula, formula]
  rfl

def simplexRev (m : Nat) : Hom (simplex m) (op (simplex m)) :=
  ⟨fun a => rev a, fun i _ z => (rev_comp z i).symm⟩

theorem η_target (m : Nat) :
    (π₁ (simplex (dim m))).comp (η m) = simplexMap (r m) :=
  Hom.ext fun z => Q_r z

theorem η_source (m : Nat) :
    (π₀ (simplex (dim m))).comp (η m) = (flip (simplexMap (l m))).comp (simplexRev m) :=
  Hom.ext fun z => Q_l z

theorem swap_ne_reversal :
    (swap (simplex 1)).hom ≠ act (simplexRev 1) := by
  intro h
  let z : (tw (simplex 1)).level 0 0 := ⟨fun _ => 0,fun _ => Fin.le_refl 0⟩
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg (fun g : Hom (tw (simplex 1))
    (tw (op (simplex 1))) => (g.app (m := 0) (n := 0) z).fn 0) h)

def reverse (m : Nat) (X : Double.{u}) : Hom (maps m X) (maps m (op X)) where
  app f := ⟨fun z => f.app (z.1, rev z.2), by
    intro i j h d a b z
    refine Eq.trans ?_ (f.nat (rev a) b (z.1, rev z.2))
    exact congrArg f.app (Prod.ext (Prod.ext ((only _).trans (only _).symm) rfl)
      (rev_comp z.2 a).symm)⟩
  nat := by
    intro k j i n a b f
    rfl

theorem compare_target (m : Nat) (X : Double.{u}) :
    (post m (π₁ X)).comp (compare m X).hom = pre (r m) X := by
  apply Hom.ext
  intro k n f
  change (π₁ X).comp ((compare m X).hom.app (m := k) (n := n) f) = _
  rw [formula]
  apply Hom.ext
  intro i j z
  refine Eq.trans (f.nat (r i) (.id j) ((collapse _, z.1.2),Q z.2)).symm ?_
  exact congrArg f.app (Prod.ext (Prod.ext (only z.1.1).symm rfl) (Q_r z.2))

theorem compare_source (m : Nat) (X : Double.{u}) :
    (post m (π₀ X)).comp (compare m X).hom = (reverse m X).comp (pre (l m) X) := by
  apply Hom.ext
  intro k n f
  change (π₀ X).comp ((compare m X).hom.app (m := k) (n := n) f) = _
  rw [formula]
  apply Hom.ext
  intro i j z
  refine Eq.trans (f.nat (l i) (.id j) ((collapse _, z.1.2),Q z.2)).symm ?_
  exact congrArg f.app (Prod.ext (Prod.ext (only z.1.1).symm rfl) (Q_l z.2))

/-- Two identity vertices in the twisted opposite of a simplex cannot be
connected by a horizontal edge unless their underlying vertices agree. -/
theorem edge_at_identities {x y : Fin (m+1)}
    (e : (tw (op (simplex m))).level 1 0)
    (hx : (tw (op (simplex m))).pull (.vertex 0) (.id 0) e = Transfer.Geometric.constAt x)
    (hy : (tw (op (simplex m))).pull (.vertex 1) (.id 0) e = Transfer.Geometric.constAt y) :
    x = y := by
  let g : Transfer.Arrow (dim 1) m := e
  have h (i : Fin 2) (z : Fin (m+1))
      (eq : (tw (op (simplex m))).pull (.vertex i) (.id 0) e =
        Transfer.Geometric.constAt z) :
      g (l 1 i.rev) = z ∧ g (r 1 i) = z := by
    change g.comp (rev (Q (.vertex i))) = Transfer.Geometric.constAt z at eq
    rw [rev_Q] at eq
    have hl := congrArg (fun k : Transfer.Arrow (dim 0) m => k.comp (l 0)) eq
    have hr := congrArg (fun k : Transfer.Arrow (dim 0) m => k.comp (r 0)) eq
    change g.comp ((Q (.vertex i)).comp (l 0)) = _ at hl
    change g.comp ((Q (.vertex i)).comp (r 0)) = _ at hr
    rw [Q_l] at hl
    rw [Q_r] at hr
    exact ⟨congrArg (fun k : Transfer.Arrow 0 m => k 0) hl,
      congrArg (fun k : Transfer.Arrow 0 m => k 0) hr⟩
  obtain ⟨hx₀,hx₁⟩ := h 0 x hx
  obtain ⟨hy₀,hy₁⟩ := h 1 y hy
  apply le_antisymm
  · rw [← hx₁, ← hy₁]
    exact g.mono ((r 1).mono (by decide))
  · rw [← hx₀, ← hy₀]
    exact g.mono ((l 1).mono (by decide))

end Geometry

end
end RSTT.Simplicial.DirectedUniverse.Modal.OpenCodes
