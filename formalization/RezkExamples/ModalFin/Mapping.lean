import ModalFin.External

/-!
# The actual fixed-endpoint mapping spaces

In the classifying diagram for a 1-category, every vertical ladder
between arrows with *constant* ends is a constant ladder. Both directions
of the comparison are explicit.
-/
namespace ModalFin.Cat
open Stage
universe u v

namespace Grid
variable {C : Cat.{u,v}} {i : Stage}

theorem ext {D E : C.Grid i} (o : ∀ a, D.obj a = E.obj a)
    (m : ∀ a b p, HEq (D.map a b p) (E.map a b p)) : D = E := by
  have h := funext o
  cases D; cases E; cases h
  have k := funext fun a => funext fun b => funext fun p => eq_of_heq (m a b p)
  cases k
  rfl

theorem compare_map {D E : C.Grid i} (e : D = E) (a b : Index i) (p : a.1 ≤ b.1) :
    HEq (D.map a b p) (E.map a b p) := by cases e; rfl

end Grid

variable {C : Cat.{u,v}} {m n : Nat}

/-- Prescribe both endpoints across an entire vertical simplex. -/
def Arrow (C : Cat.{u,v}) (x y : C.Obj) (n : Nat) :=
  {D : C.Grid ⟨1,n⟩ //
    D.pull (vertex ⟨1,n⟩ 0) = Grid.constant _ x ∧
    D.pull (vertex ⟨1,n⟩ 1) = Grid.constant _ y}

namespace Arrow
variable {x y : C.Obj}

def raise (C : Cat.{u,v}) (x y : C.Obj) (n : Nat) (f : C.Hom x y) :
    C.Arrow x y n :=
  ⟨(Grid.edge (C := C) x y f).pull ⟨.id _, .const 0⟩, rfl, rfl⟩

def pull (D : C.Arrow x y n) (a : Ord m n) : C.Arrow x y m :=
  ⟨D.val.pull ⟨.id _, a⟩,
    congrArg (fun e : C.Grid ⟨0,n⟩ => e.pull (i := ⟨0,m⟩) ⟨.id _, a⟩) D.property.1,
    congrArg (fun e : C.Grid ⟨0,n⟩ => e.pull (i := ⟨0,m⟩) ⟨.id _, a⟩) D.property.2⟩

theorem raise_pull (f : C.Hom x y) (a : Ord m n) :
    pull (raise C x y n f) a = raise C x y m f := rfl

theorem source (D : C.Arrow x y n) (r : V n) : D.val.obj (0,r) = x :=
  congrArg (fun e : C.Grid ⟨0,n⟩ => e.obj (0,r)) D.property.1

theorem target (D : C.Arrow x y n) (r : V n) : D.val.obj (1,r) = y :=
  congrArg (fun e : C.Grid ⟨0,n⟩ => e.obj (0,r)) D.property.2

theorem over_source (D : C.Arrow x y n) (r s : V n) :
    HEq (D.val.map (0,r) (0,s) (Fin.le_refl _)) (C.one x) :=
  Grid.compare_map D.property.1 (0,r) (0,s) (Fin.le_refl _)

theorem over_target (D : C.Arrow x y n) (r s : V n) :
    HEq (D.val.map (1,r) (1,s) (Fin.le_refl _)) (C.one y) :=
  Grid.compare_map D.property.2 (0,r) (0,s) (Fin.le_refl _)

def lower (D : C.Arrow x y n) : C.Hom x y :=
  cast (show C.Hom (D.val.obj (0,0)) (D.val.obj (1,0)) = C.Hom x y by rw [D.source, D.target])
    (D.val.map (0,0) (1,0) (Fin.zero_le _))

theorem bottom (D : C.Arrow x y n) :
    HEq (D.val.map (0,0) (1,0) (Fin.zero_le _)) (lower D) :=
  (cast_heq _ _).symm

private theorem composite {a b c d e f : C.Obj}
    (qa : a = d) (qb : b = e) (qc : c = f)
    {p : C.Hom a b} {p' : C.Hom d e} {q : C.Hom b c} {q' : C.Hom e f}
    (hp : HEq p p') (hq : HEq q q') : HEq (C.seq p q) (C.seq p' q') := by
  cases qa; cases qb; cases qc
  cases eq_of_heq hp; cases eq_of_heq hq
  rfl

theorem cross (D : C.Arrow x y n) (r s : V n) :
    HEq (D.val.map (0,r) (1,s) (Fin.zero_le _)) (D.lower) := by
  have a := composite (C := C) (D.source r) (D.source 0) (D.target 0)
    (D.over_source r 0) D.bottom
  have b := composite (C := C) (D.source r) (D.target 0) (D.target s) a (D.over_target 0 s)
  rw [D.val.mul, D.val.mul, C.left, C.right] at b
  exact b

theorem raise_lower (D : C.Arrow x y n) : raise C x y n D.lower = D := by
  symm; apply Subtype.ext; apply Grid.ext
  · rintro ⟨a, r⟩
    change Fin 2 at a
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) a with rfl | rfl
    · exact D.source r
    · exact D.target r
  · rintro ⟨a,r⟩ ⟨b,s⟩ p
    change Fin 2 at a b
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) a with rfl | rfl <;>
      rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) b with rfl | rfl
    · exact D.over_source r s
    · exact D.cross r s
    · exact False.elim ((show ¬ (1 : Fin 2) ≤ 0 by decide) p)
    · exact D.over_target r s

theorem lower_raise (f : C.Hom x y) (n : Nat) : lower (raise C x y n f) = f := rfl

def constantHom (C : Cat.{u,v}) (x y : C.Obj) (n : Nat) :
    Iso (C.Arrow x y n) (C.Hom x y) :=
  ⟨lower, raise C x y n, raise_lower, fun f => lower_raise f n⟩

theorem lower_pull (D : C.Arrow x y n) (a : Ord m n) :
    lower (D.pull a) = lower D := by
  rw [← D.raise_lower, raise_pull, lower_raise, lower_raise]

end Arrow
end ModalFin.Cat

namespace ModalFin.Family
universe u v w
variable {C : Cat.{u,v}} (F : Family.{u,v,w} C)

/-- Pointed functions recover the fixed-endpoint mapping space
even before passing to its connected components. -/
def mapping (d : F.Directed) (A B : F.finStar.Obj) (n : Nat) :
    Iso (F.finStar.Arrow A B n) (F.Based A B) :=
  (Cat.Arrow.constantHom _ _ _ _).thenIso (F.hom d A B)

theorem mapping_pull (d : F.Directed) (A B : F.finStar.Obj) {m n : Nat}
    (D : F.finStar.Arrow A B n) (a : Ord m n) :
    (F.mapping d A B m).toFun (D.pull a) = (F.mapping d A B n).toFun D :=
  congrArg (F.hom d A B).toFun (D.lower_pull a)

end ModalFin.Family
