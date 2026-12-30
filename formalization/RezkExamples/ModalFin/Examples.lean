import ModalFin.External

/-!
# Two tests of the object cut

A horizontal fold must survive. Exchanging the two non-basepoints
must also give a nonconstant vertical loop at that object.
-/
namespace ModalFin.Examples

abbrev points := decode.{0}.pointed

abbrev standard (n : Nat) : points.Obj := ⟨Fin (n+1), 0⟩

theorem finite (n : Nat) : decode.finitePointed (standard n) :=
  ⟨n+1, ⟨Iso.refl _⟩⟩

def fold : points.Hom (standard 2) (standard 1) :=
  ⟨fun i => if i = 0 then 0 else 1, rfl⟩

def foldGrid := Cat.Grid.edge (C := points) (standard 2) (standard 1) fold

theorem fold_allowed :
    (points.selected decode.finitePointed).holds _ foldGrid :=
  Cat.edge_full (C := points) fold _ (finite _) (finite _)

theorem fold_excluded :
    ¬ (points.naive decode.finitePointed).holds _ foldGrid := by
  intro h
  obtain ⟨inv⟩ := Cat.edge_naive_inverse (C := points) fold _ h
  have p : inv.back.val 1 = (1 : Fin 3) :=
    congrArg (fun f : points.Hom (standard 2) (standard 2) => f.val 1) inv.left
  have q : inv.back.val 1 = (2 : Fin 3) :=
    congrArg (fun f : points.Hom (standard 2) (standard 2) => f.val 2) inv.left
  exact (by decide : (1 : Fin 3) ≠ 2) (p.symm.trans q)

theorem fold_action :
    ((decode.readGrid.app _ ⟨foldGrid, fold_allowed⟩).map (0,0) (1,0) (by decide)).val (2 : Fin 3) =
      (1 : Fin 2) := rfl

def swap : points.Hom (standard 2) (standard 2) :=
  ⟨fun i => if i = 0 then 0 else if i = 1 then 2 else 1, rfl⟩

def swapInv : Cat.Inverse (C := points) swap := by
  have p : points.seq swap swap = points.one (standard 2) :=
    Subtype.ext (funext (show ∀ i : Fin 3, swap.val (swap.val i) = i by decide))
  exact ⟨swap, p, p⟩

def coordinate (r : Fin 2) : points.Hom (standard 2) (standard 2) :=
  if r = 0 then points.one (standard 2) else swap

def coordinateInv (r : Fin 2) : Cat.Inverse (C := points) (coordinate r) := by
  unfold coordinate
  split
  · exact ⟨_, points.left _, points.right _⟩
  · exact swapInv

def verticalSwap : points.Grid ⟨0,1⟩ where
  obj _ := standard 2
  map a b _ := points.seq (coordinateInv a.2).back (coordinate b.2)
  unit a := (coordinateInv a.2).right
  mul a b c _ _ := by
    rw [points.assoc, ← points.assoc (coordinate b.2), (coordinateInv b.2).left, points.left]

theorem vertical_allowed :
    (points.selected decode.finitePointed).holds _ verticalSwap := fun _ _ => finite 2

def loop := decode.readGrid.app _ ⟨verticalSwap, vertical_allowed⟩

theorem swap_endpoints :
    loop.obj (0,0) = loop.obj (0,1) := rfl

theorem swap_action :
    (loop.map (0,0) (0,1) (Fin.le_refl _)).val (1 : Fin 3) = (2 : Fin 3) := rfl

theorem swap_nondegenerate (D : decode.finStar.Grid ⟨0,0⟩) :
    loop ≠ D.pull (Stage.Arr.mk (i := ⟨0,1⟩) (.id 0) (.const 0)) := by
  intro h
  have p : ∀ G : decode.finStar.Grid ⟨0,1⟩,
      G = D.pull (Stage.Arr.mk (.id 0) (.const 0)) →
      ∀ x : decode.fiber (G.obj (0,0)), ∀ e : G.obj (0,0) = G.obj (0,1),
      (G.map (0,0) (0,1) (Fin.le_refl _)).val x = cast (congrArg decode.fiber e) x := by
    rintro _ rfl x e
    change (D.map (0,0) (0,0) _).val x = _
    rw [D.unit]
    rfl
  exact (by decide : (2 : Fin 3) ≠ 1) (p loop h (1 : Fin 3) rfl)

end ModalFin.Examples
