import TriangulatedModel.TriangleNerve

/-!
# The leading cut of a finite chain

Split a rank into its first bit and the remaining rank.
The inverse adds the two numbers. Its domain is precisely
the pairs for which the next cut lies below the first bit.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory


namespace Context.A2.Clipped
open RSTT.Triangulated.Simplicial


def bit (n : ℕ) : Fin (n+1) →o Fin 2 :=
  ⟨fun i => ⟨min i.val 1,by omega⟩,by
    intro a b h
    exact min_le_min_right 1 (show a.val ≤ b.val from h)⟩

def rest (n : ℕ) : Fin (n+2) →o Fin (n+1) :=
  ⟨fun i => ⟨i.val - 1,by omega⟩,by
    intro a b h
    exact Nat.sub_le_sub_right h 1⟩

variable {n : ℕ}

def add (i : Fin 2) (j : Fin (n+1)) : Fin (n+2) :=
  ⟨i.val + j.val,by omega⟩

theorem bit_add (i : Fin 2) (j : Fin (n+1)) (h : bit n j ≤ i) :
    bit (n+1) (add i j) = i := by
  apply Fin.ext
  change min j.val 1 ≤ i.val at h
  change min (i.val+j.val) 1 = i.val
  omega

theorem rest_add (i : Fin 2) (j : Fin (n+1)) (h : bit n j ≤ i) :
    rest n (add i j) = j := by
  apply Fin.ext
  change min j.val 1 ≤ i.val at h
  change i.val+j.val-1 = j.val
  omega

theorem add_split (k : Fin (n+2)) : add (bit (n+1) k) (rest n k) = k := by
  apply Fin.ext
  change min k.val 1 + (k.val - 1) = k.val
  omega

abbrev chain (n : ℕ) := nerve.{u} (Fin (n+1))
abbrev cut (n : ℕ) : chain.{u} n ⟶ interval := post (bit n)
abbrev drop (n : ℕ) : chain.{u} (n+1) ⟶ chain n := post (rest n)

def addMap {P : Shape} (i : Interval.Value.{u} P)
    (j : ULift.{u} (P.points →o Fin (n+1))) : P.points →o Fin (n+2) :=
  ⟨fun m => add (i.down m) (j.down m),fun _ _ h =>
    Nat.add_le_add (i.down.monotone h) (j.down.monotone h)⟩

variable {X : Cubes.{u}} (a : X ⟶ interval) (b : X ⟶ chain n)

def combine : X ⟶ chain (n+1) where
  app P :=
    { app := fun d => ↾fun x => ULift.up.{u} (addMap (n:=n) (read a P d x) ((b.app P).app d x))
      naturality := by
        intro d e t
        ext x
        apply ULift.ext
        exact congrArg₂ (addMap (P:=P.unop) (n:=n))
          (ConcreteCategory.congr_hom ((a.app P).naturality t) x)
          (ConcreteCategory.congr_hom ((b.app P).naturality t) x) }
  naturality := by
    intro P Q f
    ext d x
    apply ULift.ext
    exact congrArg₂ (addMap (P:=Q.unop) (n:=n))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (a.naturality f) d) x)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (b.naturality f) d) x)

theorem cut_combine (h : Below (b ≫ cut n) a) : combine a b ≫ cut _ = a := by
  ext P d x
  apply ULift.ext
  apply OrderHom.ext
  funext z
  exact bit_add _ _ (h P d x z)

theorem drop_combine (h : Below (b ≫ cut n) a) : combine a b ≫ drop n = b := by
  ext P d x
  apply ULift.ext
  apply OrderHom.ext
  funext z
  exact rest_add _ _ (h P d x z)

theorem combine_split (t : X ⟶ chain (n+1)) : combine (t ≫ cut _) (t ≫ drop n) = t := by
  ext P d x
  apply ULift.ext
  apply OrderHom.ext
  funext z
  exact add_split _

theorem cut_drop (t : X ⟶ chain (n+1)) : Below (t ≫ drop n ≫ cut n) (t ≫ cut _) := by
  intro P d x z
  let k : ULift.{u} (P.unop.points →o Fin (n+2)) := (t.app P).app d x
  change min ((k.down z).val - 1) 1 ≤ min (k.down z).val 1
  omega

theorem ext {p q : X ⟶ chain (n+1)}
    (e : p ≫ cut _ = q ≫ cut _) (f : p ≫ drop n = q ≫ drop n) : p = q :=
  (combine_split p).symm.trans ((congrArg₂ combine e f).trans (combine_split q))

end Context.A2.Clipped
end RSTT.Triangulated
