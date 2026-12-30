import FamilyTransfer.Lifts.Transport
import FamilyTransfer.Geometry.Vertical

/-!
# Lifting simplices by their initial vertex

The map Δ[d] × Δ[1] → Δ[d] runs from the constant vertex 0 to
the identity. Its restriction at 0 in the first variable is constant.
This gives a direct proof of the strict lifting statement in every
dimension and a comparison with composition by triangles.
-/
namespace RSTT.Simplicial.Families.Covariant
open Transfer Transfer.Double Transfer.Geometric

universe a e w r
variable {A : Double.{a}} {E : Double.{e}} {W : Double.{w}} {V : Double.{r}}
  {p : Hom E A} {x y : Hom W A} {f : Directed x y} {u : Sec p x} {v : Sec p y}

namespace Cone
variable {d : Nat}

def vertex (W : Double) (i : Fin (d+1)) : Hom W (prod W (simplexAt d)) :=
  ⟨fun z => (z, constAt i), fun _ _ _ => rfl⟩

def contract {m : Nat} (a : Arrow m d) (b : Arrow m 1) : Arrow m d where
  fn i := if b i = 0 then 0 else a i
  mono := by
    intro i j h
    split
    · exact Fin.zero_le _
    next e =>
      have r : b j ≠ 0 := fun g => e (Fin.le_antisymm (g ▸ b.mono h) (Fin.zero_le _))
      rw [ite_eq_right r]
      exact a.mono h

def sweep (W : Double) (d : Nat) :
    Directed ((vertex W (0 : Fin (d+1))).comp (fst _ _)) (.id _) where
  run := ⟨fun z => (z.1.1,contract z.1.2 z.2),fun _ _ _ => rfl⟩
  src := rfl
  tgt := rfl

theorem fixed (W : Double) (d : Nat) :
    (sweep W d).run.comp (over (vertex W 0) intervalObject) =
      (vertex W 0).comp (fst _ _) := by
  apply Hom.ext
  intro m n z
  refine Prod.ext rfl ?_
  apply Arrow.ext
  intro i
  change (if (show Arrow m 1 from z.2) i = 0 then (0 : Fin (d+1)) else 0) = 0
  split <;> rfl

variable (s : Strict p) (t : Hom (prod W (simplexAt d)) A) (a : Sec p (t.comp (vertex W 0)))

def fill : Sec p t := s.transport ((sweep W d).post t) (a.pull (fst _ _))

theorem initial : (fill s t a).pull (vertex W 0) = a := by
  have eq : (((sweep W d).post t).pre (vertex W 0)) = Directed.refl (t.comp (vertex W 0)) :=
    Directed.ext (congrArg t.comp (fixed W d))
  exact (s.pull ((sweep W d).post t) (a.pull (fst _ _)) (vertex W 0)).symm.trans
    ((congrArg (fun k => s.transport k a) eq).trans (s.identity a))

include s in
theorem unique {l k : Hom (prod W (simplexAt d)) E}
    (h : p.comp l = p.comp k) (g : l.comp (vertex W 0) = k.comp (vertex W 0)) : l = k := by
  have e : ((sweep W d).post l).run = ((sweep W d).post k).run :=
    s.determine (congrArg (fun b => Hom.comp b (sweep W d).run) h)
      (congrArg (fun b => Hom.comp b (fst _ _)) g)
  exact congrArg (fun b => Hom.comp b (pinAt _ 1)) e

theorem natural (j : Hom V W) :
    fill s (t.comp (over j _)) (a.pull j) = (fill s t a).pull (over j _) :=
  Sec.ext (unique s (by
    exact (fill s _ _).lies.trans ((fill s t a).pull _).lies.symm)
    ((congrArg Sec.map (initial s _ _)).trans
      (congrArg (fun k => Sec.map (Sec.pull k j)) (initial s t a)).symm))

end Cone

namespace Strict
variable {z : Hom W A}
open Cone

/-- Functoriality holds for every specified triangle, without a Segal
hypothesis on the base or the total space. -/
theorem triangle (s : Strict p) (u : Sec p x) (f : Directed x y) (g : Directed y z)
    (h : Directed x z) (t : Hom (prod W (simplexAt 2)) A)
    (l : t.comp (edgeFace W e01) = f.run) (r : t.comp (edgeFace W e12) = g.run)
    (b : t.comp (edgeFace W e02) = h.run) :
    s.transport h u = s.transport g (s.transport f u) := by
  let a : Sec p (t.comp (vertex W 0)) :=
    ⟨u.map, u.lies.trans (f.src.symm.trans
      (congrArg (fun k => Hom.comp k (pinAt W 0)) l.symm))⟩
  let q := fill s t a
  have side (e : Arrow 1 2) :
      p.comp (q.map.comp (edgeFace W e)) = t.comp (edgeFace W e) :=
    congrArg (fun k => Hom.comp k (edgeFace W e)) q.lies
  have source : q.map.comp (vertex W 0) = u.map := congrArg Sec.map (initial s t a)
  have first : (s.lift f u).run = q.map.comp (edgeFace W e01) :=
    s.determine ((s.lift f u).lies.trans ((side e01).trans l).symm)
      ((s.lift f u).starts.trans source.symm)
  have second : (s.lift g (s.transport f u)).run = q.map.comp (edgeFace W e12) :=
    s.determine ((s.lift g _).lies.trans ((side e12).trans r).symm)
      ((s.lift g _).starts.trans (congrArg (fun k => Hom.comp k (pinAt W 1)) first))
  have diag : (s.lift h u).run = q.map.comp (edgeFace W e02) :=
    s.determine ((s.lift h u).lies.trans ((side e02).trans b).symm)
      ((s.lift h u).starts.trans source.symm)
  exact Sec.ext ((congrArg (fun k => Hom.comp k (pinAt W 1)) diag).trans
    (congrArg (fun k => Hom.comp k (pinAt W 1)) second).symm)

theorem compose (s : Strict p) (r : Inverse (rs55 A))
    (u : Sec p x) (f : Directed x y) (g : Directed y z) :
    s.transport (Vertical.compose f g r) u = s.transport g (s.transport f u) :=
  s.triangle u f g _ (Vertical.triangle f g r) (Vertical.left _ _ _) (Vertical.right _ _ _) rfl

end Strict
end RSTT.Simplicial.Families.Covariant
