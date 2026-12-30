import DirectedInverse.Cut

/-!
# The degree-one weighted limit of Cavallo–Riehl–Sattler 6.1.4

A simplex over t is a simplex of the target together with a lift to the
source on every restriction where t is zero. Compatibility with the
function is imposed on the entire initial region.
-/
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Inverse
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Families.Covariant Transfer.Geometric
universe u v w r
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000


variable {A B Γ : Double.{u}} {X : Double.{v}} {Y : Double.{w}}
  {m n k l : ℕ}

structure Cell (f : Hom A B) (m n : ℕ) where
  t : Arrow m 1
  value : B.level m n
  source : ∀ {k l} (i : Arrow k m) (_j : Arrow l n), t.comp i = constAt 0 → A.level k l
  compat : ∀ {k l} (i : Arrow k m) (j : Arrow l n) h,
    f.app (source i j h) = B.pull i j value
  nat : ∀ {k l r s} (i : Arrow k m) (j : Arrow l n) h (a : Arrow r k) (b : Arrow s l),
    A.pull a b (source i j h) =
      source (i.comp a) (j.comp b) (congrArg (fun y : Arrow k 1 => y.comp a) h)

namespace Cell
variable {f : Hom A B}

theorem ext {x y : Cell f m n} (e : x.t = y.t) (v : x.value = y.value)
    (d : ∀ {k l} (i : Arrow k m) (j : Arrow l n) h h',
      x.source i j h = y.source i j h') : x = y := by
  cases x
  cases y
  cases e
  cases v
  congr 1
  funext k l i j h
  exact d i j h h

def restrict (i : Arrow k m) (j : Arrow l n) (x : Cell f m n) : Cell f k l where
  t := x.t.comp i
  value := B.pull i j x.value
  source a b h := x.source (i.comp a) (j.comp b) h
  compat a b h := (x.compat (i.comp a) (j.comp b) h).trans (B.comp i j a b _).symm
  nat a b h c d := x.nat (i.comp a) (j.comp b) h c d

def atZero (x : Cell f m n) (h : x.t = constAt 0) : A.level m n :=
  x.source (.id m) (.id n) h

theorem congr {x y : Cell f m n} (e : x = y) (s : x.t = constAt 0)
    (t : y.t = constAt 0) : x.atZero s = y.atZero t := by cases e; rfl

theorem atZero_eq (x : Cell f m n) (e : x.t = constAt 0) :
    f.app (x.atZero e) = x.value := (x.compat (.id m) (.id n) e).trans (B.id _)

end Cell

variable (f : Hom A B)

def collage : Double.{u} where
  level := Cell f
  pull i j := Cell.restrict i j
  id x := Cell.ext rfl (B.id x.value) (fun _ _ _ _ => rfl)
  comp i j a b x := Cell.ext rfl (B.comp i j a b x.value) (fun _ _ _ _ => rfl)

def index : Hom (collage f) intervalObject :=
  ⟨fun z => z.t,fun _ _ _ => rfl⟩

def target : Hom (collage f) B :=
  ⟨fun z => z.value,fun _ _ _ => rfl⟩

def display (q : Hom B Γ) : Hom (collage f) (prod Γ intervalObject) :=
  pair (q.comp (target f)) (index f)

def source (v : Hom X (collage f)) : Hom (cut ((index f).comp v)) A where
  app z := (v.app z.val).atZero z.property
  nat i j z := by
    refine Eq.trans (Cell.congr (v.nat i j z.val) _ ?_) ?_
    · exact congrArg (fun y : Arrow _ 1 => y.comp i) (show (v.app z.val).t = constAt 0 from z.property)
    · exact ((v.app z.val).nat (.id _) (.id _) z.property i j).symm

theorem source_eq (v : Hom X (collage f)) :
    f.comp (source f v) = (target f).comp (v.comp (incl ((index f).comp v))) :=
  Hom.ext fun z => (v.app z.val).atZero_eq z.property

theorem source_over (p : Hom A Γ) (q : Hom B Γ) (e : q.comp f = p) (v : Hom X (collage f)) :
    p.comp (source f v) = ((q.comp (target f)).comp v).comp (incl ((index f).comp v)) := by
  rw [← e]
  exact congrArg q.comp (source_eq f v)

variable {f}

def assemble (t : Hom X intervalObject) (b : Hom X B) (a : Hom (cut t) A)
    (w : f.comp a = b.comp (incl t)) : Hom X (collage f) where
  app z := {
    t := t.app z
    value := b.app z
    source i j h := a.app ⟨X.pull i j z,(t.nat i j z).trans h⟩
    compat i j h := (Hom.at w ⟨X.pull i j z,(t.nat i j z).trans h⟩).trans (b.nat i j z)
    nat i j h c d := (a.nat c d ⟨X.pull i j z,(t.nat i j z).trans h⟩).symm.trans
      (congrArg a.app (Subtype.ext (X.comp _ _ _ _ _))) }
  nat i j z := Cell.ext (t.nat i j z) (b.nat i j z)
    (fun c d _ _ => congrArg a.app (Subtype.ext (X.comp i j c d z)))

theorem assemble_restrict (t : Hom X intervalObject) (b : Hom X B) (a : Hom (cut t) A)
    (w : f.comp a = b.comp (incl t)) (i : Hom Y X) (v : Hom Y (collage f))
    (te : t.comp i = (index f).comp v) (be : b.comp i = (target f).comp v)
    (ae : ∀ {k l} (z : Y.level k l) h h',
      a.app ⟨i.app z,h⟩ = (v.app z).atZero h') :
    (assemble t b a w).comp i = v := by
  apply Hom.ext
  intro m n z
  apply Cell.ext (Hom.at te z) (Hom.at be z)
  intro k l s d h h'
  have e : t.app (i.app (Y.pull s d z)) = constAt 0 := by
    rw [i.nat,t.nat]; exact h
  exact (congrArg a.app (Subtype.ext (i.nat s d z).symm)).trans
    ((ae (Y.pull s d z) e (congrArg Cell.t (v.nat s d z) |>.trans h')).trans
      (Cell.congr (v.nat s d z) _ h'))

def first (f : Hom A B) : Hom A (collage f) where
  app x := {
    t := constAt 0
    value := f.app x
    source i j _ := A.pull i j x
    compat i j _ := f.nat i j x
    nat i j _ a b := A.comp i j a b x }
  nat i j x := Cell.ext rfl (f.nat i j x) (fun c d _ _ => A.comp i j c d x)

def last (f : Hom A B) : Hom B (collage f) where
  app x := {
    t := constAt 1
    value := x
    source i j h := False.elim (by
      have g := congrArg (fun y : Arrow _ 1 => y 0) h
      exact (by decide : (1 : Fin 2) ≠ 0) g)
    compat i j h := False.elim ((by decide : (1 : Fin 2) ≠ 0)
      (congrArg (fun y : Arrow _ 1 => y 0) h))
    nat i j h a b := False.elim ((by decide : (1 : Fin 2) ≠ 0)
      (congrArg (fun y : Arrow _ 1 => y 0) h)) }
  nat i j z := Cell.ext rfl rfl (fun _ _ h _ => False.elim ((by decide : (1 : Fin 2) ≠ 0)
    (congrArg (fun y : Arrow _ 1 => y 0) h)))

theorem first_eq (z : Cell f m n) (h : z.t = constAt 0) :
    (first f).app (z.atZero h) = z :=
  Cell.ext h.symm (z.atZero_eq h) (fun i j _ _ => z.nat (.id _) (.id _) h i j)

theorem last_eq (z : Cell f m n) (h : z.t = constAt 1) :
    (last f).app z.value = z :=
  Cell.ext h.symm rfl (fun i j e _ => False.elim ((by decide : (1 : Fin 2) ≠ 0)
    (congrArg (fun y : Arrow _ 1 => y 0) e)))

def cylinder (f : Hom A B) : Hom (prod A intervalObject) (collage f) :=
  assemble (snd _ _) (f.comp (fst _ _)) ((fst _ _).comp (incl _)) rfl

theorem cylinder_zero (f : Hom A B) : (cylinder f).comp (pinAt A 0) = first f := rfl

theorem cylinder_one (f : Hom A B) : (cylinder f).comp (pinAt A 1) = (last f).comp f :=
  Hom.ext fun z => (last_eq ((cylinder f).app (z,constAt 1)) rfl).symm

end
end RSTT.Simplicial.DirectedUniverse.Inverse
