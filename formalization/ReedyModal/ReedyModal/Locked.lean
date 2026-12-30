import ReedyModal.Elimination

/-!
The presheaf lock left adjoint to horizontal flattening. The quotient
takes horizontal components separately in every vertical degree.
No claim of homotopy invariance is made for this left adjoint.
-/
open CategoryTheory HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Transfer.Geometric Families.Covariant Inverse Transport
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

namespace Resolved
variable {B E X Y : Double.{u}} {p : Hom E B}
open OpenCodes.Geometry

namespace Lock
variable {m n k l : Nat}

inductive Joined (X : Double.{u}) (n : Nat) : X.level 0 n → X.level 0 n → Prop where
  | cell {m : Nat} (x : X.level m n) (i j : Fin (m+1)) :
    Joined X n (X.pull (.vertex i) (.id n) x) (X.pull (.vertex j) (.id n) x)

abbrev cls {X : Double.{u}} {n : Nat} (x : X.level 0 n) := Quot.mk (Joined X n) x

def restrict (b : Transfer.Arrow l n) : Quot (Joined X n) → Quot (Joined X l) :=
  Quot.lift (fun x => cls (X := X) (X.pull (.id 0) b x)) (by
    intro x y h
    cases h with
    | @cell m z i j =>
      apply Quot.sound
      have e := Joined.cell (X.pull (.id m) b z) i j
      rw [X.comp,X.comp] at e
      rw [X.comp,X.comp]; exact e)

def Q (X : Double.{u}) : Double.{u} where
  level _ n := Quot (Joined X n)
  pull _ b := restrict b
  id z := Quot.inductionOn z fun x => congrArg (cls (X := X)) (X.id x)
  comp _ b _ d z := Quot.inductionOn z fun x =>
    congrArg (cls (X := X)) (X.comp (.id 0) b (.id 0) d x)

def key (X : Double.{u}) : Hom X (Q X) where
  app {m n} x := cls (X := X) (X.pull (.vertex 0) (.id n) x)
  nat := by
    intro k l m n a b x
    change cls (X := X) (X.pull _ _ (X.pull _ _ x)) =
      cls (X := X) (X.pull (.id 0) b (X.pull (.vertex 0) (.id n) x))
    have e := congrArg (restrict b) (Quot.sound (Joined.cell x (a 0) 0))
    refine Eq.trans ?_ e
    change _ = cls (X := X) (X.pull (.id 0) b (X.pull (.vertex (a 0)) (.id n) x))
    rw [X.comp,X.comp]; rfl

def action (f : Hom X Y) : Hom (Q X) (Q Y) where
  app := Quot.lift (fun x => cls (X := Y) (f.app x)) (by
    intro x y h
    cases h with
    | cell z i j =>
      rw [f.nat,f.nat]; exact Quot.sound (Joined.cell _ _ _))
  nat _ b z := Quot.inductionOn z fun x => congrArg (cls (X := Y)) (f.nat (.id 0) b x)

theorem key_natural (f : Hom X Y) : (action f).comp (key X) = (key Y).comp f :=
  Hom.ext fun x => congrArg (cls (X := Y)) (f.nat (.vertex 0) (.id _) x)

theorem action_id (X : Double.{u}) : action (.id X) = .id _ :=
  Hom.ext fun z => Quot.inductionOn z fun _ => rfl

theorem action_comp (g : Hom Y B) (f : Hom X Y) :
    action (g.comp f) = (action g).comp (action f) :=
  Hom.ext fun z => Quot.inductionOn z fun _ => rfl

def ascend (f : Hom (Q X) B) : Hom X (flat B) := (flatMap f).comp (key X)

def descend (g : Hom X (flat B)) : Hom (Q X) B where
  app {m n} := Quot.lift (fun x => (OpenCodes.Geometry.forget B).app (m := m) (g.app (m := 0) x)) (by
    intro x y h
    cases h with
    | cell z i j => rw [g.nat,g.nat]; rfl)
  nat := by
    intro k l m n a b z
    refine Quot.inductionOn z fun x => ?_
    exact (congrArg ((OpenCodes.Geometry.forget B).app (m := k)) (g.nat (.id 0) b x)).trans
      ((OpenCodes.Geometry.forget B).nat a b (g.app (m := 0) x))

theorem beta (f : Hom (Q X) B) : descend (ascend f) = f := by
  apply Hom.ext; intro m n z
  refine Quot.inductionOn z fun x => ?_
  let i : Transfer.Arrow m 0 := ⟨fun _ => 0, fun _ => Fin.le_refl _⟩
  have h : Transfer.Arrow.vertex (n := 0) 0 = .id 0 :=
    Transfer.Arrow.ext fun _ => (show ∀ i j : Fin 1, i = j by decide) _ _
  change B.pull i (.id n) (f.app (m := 0) (cls (X := X) (X.pull (.vertex 0) (.id n) x))) =
    f.app (cls (X := X) x)
  rw [h,X.id,← f.nat]
  exact congrArg (f.app (m := m)) (congrArg (cls (X := X)) (X.id x))

theorem eta (g : Hom X (flat B)) : ascend (descend g) = g := by
  apply Hom.ext; intro m n x
  let i : Transfer.Arrow 0 0 := ⟨fun _ => 0, fun _ => Fin.le_refl _⟩
  have h : i = .id 0 := Transfer.Arrow.ext fun _ => (show ∀ i j : Fin 1, i = j by decide) _ _
  change B.pull i (.id n) (g.app (X.pull (.vertex 0) (.id n) x)) = _
  rw [g.nat,h,B.id]; exact B.id _

theorem ascend_pull (f : Hom (Q X) B) (g : Hom Y X) :
    ascend (f.comp (action g)) = (ascend f).comp g :=
  congrArg (flatMap f).comp (key_natural g)

theorem descend_pull (f : Hom X (flat B)) (g : Hom Y X) :
    descend (f.comp g) = (descend f).comp (action g) :=
  Hom.ext fun z => Quot.inductionOn z fun _ => rfl

theorem ascend_post (f : Hom (Q X) E) (p : Hom E B) :
    ascend (p.comp f) = (flatMap p).comp (ascend f) := rfl

theorem descend_post (f : Hom X (flat E)) (p : Hom E B) :
    descend ((flatMap p).comp f) = p.comp (descend f) := by
  rw [← eta f, ← ascend_post,beta,beta]

variable {a : Hom (Q X) B}

def annotate (t : Sec p a) : Sec (flatMap p) (ascend a) :=
  ⟨ascend t.map,congrArg ascend t.lies⟩

def read (t : Sec (flatMap p) (ascend a)) : Sec p a :=
  ⟨descend t.map, (descend_post _ _).symm.trans ((congrArg descend t.lies).trans (beta _))⟩

theorem var_beta (t : Sec p a) : read (annotate t) = t := Sec.ext (beta _)
theorem var_eta (t : Sec (flatMap p) (ascend a)) : annotate (read t) = t := Sec.ext (eta _)
theorem annotate_pull (t : Sec p a) (g : Hom Y X) :
    (annotate (t.pull (action g))).map = (annotate t).map.comp g := ascend_pull t.map g

end Lock
end Resolved
end
end RSTT.Simplicial.DirectedUniverse.Modal
