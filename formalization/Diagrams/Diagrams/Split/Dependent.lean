import Diagrams.Extension

/-! Dependent products of double presheaves. A section at a stage has a
value at every restriction, subject to both simplicial naturality laws. -/
namespace RSTT.Simplicial.Split
open Transfer Double Families
universe u v w

variable {E B Y : Double.{u}} {X : Double.{v}} {W : Double.{w}}
  {p : Hom E B} {q : Hom Y E} {a : Hom X B}

/-- The map between the domains of two reindexed sections. -/
def lift (p : Hom E B) (a : Hom X B) (g : Hom W X) :
    Hom (Sec.context p (a.comp g)) (Sec.context p a) :=
  Sec.extend (g.comp (Sec.drop _ _)) (Sec.var _ _)

def graph (s : Sec p a) : Hom X (Sec.context p a) :=
  Sec.extend (.id X) s

/-- Evaluation over each generalized element of the base. -/
structure Cell (p : Hom E B) (q : Hom Y E) (m n : Nat) where
  atBase : B.level m n
  val : ∀ {k l} (i : Arrow k m) (j : Arrow l n) (x : E.level k l),
    p.app x = B.pull i j atBase → Y.level k l
  over : ∀ {k l} (i : Arrow k m) (j : Arrow l n) (x : E.level k l) h, q.app (val i j x h) = x
  nat : ∀ {k l r s} (i : Arrow k m) (j : Arrow l n) (x : E.level k l) h
    (f : Arrow r k) (g : Arrow s l),
    Y.pull f g (val i j x h) = val (i.comp f) (j.comp g) (E.pull f g x)
      (by rw [p.nat,h,B.comp])

namespace Cell
variable {m n : Nat}
theorem ext {s t : Cell p q m n} (b : s.atBase = t.atBase)
    (e : ∀ {k l} (i : Arrow k m) (j : Arrow l n) x h h', s.val i j x h = t.val i j x h') :
    s = t := by
  cases s; cases t
  dsimp at b e
  cases b
  congr 1
  funext k l i j x h
  exact e i j x h h

def reindex {k l : Nat} (i : Arrow k m) (j : Arrow l n) (s : Cell p q m n) :
    Cell p q k l where
  atBase := B.pull i j s.atBase
  val f g x h := s.val (i.comp f) (j.comp g) x (by rw [h, B.comp])
  over _ _ _ _ := s.over _ _ _ _
  nat _ _ _ _ _ _ := s.nat _ _ _ _ _ _
end Cell

def sections (p : Hom E B) (q : Hom Y E) : Double where
  level := Cell p q
  pull := Cell.reindex
  id _ := Cell.ext (B.id _) (fun _ _ _ _ _ => rfl)
  comp _ _ _ _ _ := Cell.ext (B.comp _ _ _ _ _) (fun _ _ _ _ _ => rfl)

def dependent (p : Hom E B) (q : Hom Y E) : Hom (sections p q) B :=
  ⟨fun s => s.atBase, fun _ _ _ => rfl⟩

abbrev Body (q : Hom Y E) (p : Hom E B) (a : Hom X B) :=
  Sec q (Sec.var p a).map

def transpose (s : Body q p a) : Sec (dependent p q) a where
  map := {
    app := fun x => {
      atBase := a.app x
      val := fun i j y h => s.map.app ⟨(X.pull i j x, y), h.trans (a.nat i j x).symm⟩
      over := fun i j y h => Hom.at s.lies ⟨(X.pull i j x, y), h.trans (a.nat i j x).symm⟩
      nat := by
        intro k l r t i j y h f g
        refine (s.map.nat f g ⟨(X.pull i j x,y),h.trans (a.nat i j x).symm⟩).symm.trans ?_
        exact congrArg s.map.app (Subtype.ext (Prod.ext (X.comp i j f g x) rfl)) }
    nat := by
      intro k l m n i j x
      apply Cell.ext (a.nat i j x)
      intro r t f g y h h'
      exact congrArg s.map.app (Subtype.ext (Prod.ext (X.comp i j f g x) rfl)) }
  lies := rfl

def untranspose (s : Sec (dependent p q) a) : Body q p a where
  map := {
    app := fun {m n} z => (s.map.app z.val.1).val (.id m) (.id n) z.val.2
      (by rw [B.id]; exact z.property.trans (Hom.at s.lies _).symm)
    nat := by
      intro k l m n i j z
      let r : Cell p q m n := s.map.app z.val.1
      have e : p.app z.val.2 = B.pull (.id m) (.id n) r.atBase :=
        by rw [B.id]; exact z.property.trans (Hom.at s.lies _).symm
      have h {u v : Cell p q k l} (d : u = v) (x : E.level k l) (hu hv) :
          u.val (.id k) (.id l) x hu = v.val (.id k) (.id l) x hv := by cases d; rfl
      exact (h (s.map.nat i j z.val.1) _ _ (by
        rw [B.id]; change p.app (E.pull i j z.val.2) = B.pull i j r.atBase
        rw [p.nat,e,B.id])).trans (r.nat _ _ _ e i j).symm }
  lies := Hom.ext fun z => (s.map.app z.val.1).over _ _ _ _


theorem beta (s : Body q p a) : untranspose (transpose s) = s := by
  apply Sec.ext; apply Hom.ext; intro m n z
  exact congrArg s.map.app (Subtype.ext (Prod.ext (X.id _) rfl))

theorem eta (s : Sec (dependent p q) a) : transpose (untranspose s) = s := by
  apply Sec.ext; apply Hom.ext; intro m n x
  apply Cell.ext (Hom.at s.lies x).symm
  intro k l i j y h h'
  have e {u v : Cell p q k l} (d : u = v) (hu hv) :
      u.val (.id k) (.id l) y hu = v.val (.id k) (.id l) y hv := by cases d; rfl
  exact e (s.map.nat i j x) _ (by rw [B.id]; exact h')

theorem untranspose_pull (s : Sec (dependent p q) a) (g : Hom W X) :
    untranspose (s.pull g) = (untranspose s).pull (lift p a g) := rfl

theorem transpose_pull (s : Body q p a) (g : Hom W X) :
    transpose (s.pull (lift p a g)) = (transpose s).pull g := by
  have e := eta ((transpose s).pull g)
  rw [untranspose_pull, beta] at e
  exact e


/-- The dependent product solves a lifting problem if the codomain
display solves the corresponding problem over the pulled-back domain. -/
theorem transpose_lifts {U V : Double.{u}} (i : Hom U V)
    (l : ∀ a : Hom V B, Lifts (lift p a i) q) : Lifts i (dependent p q) := by
  intro f a e
  let s : Sec (dependent p q) (a.comp i) := ⟨f,e⟩
  obtain ⟨g,h,k⟩ := l a (untranspose s).map (Sec.var p a).map (untranspose s).lies
  let t : Body q p a := ⟨g,k⟩
  have ht : t.pull (lift p a i) = untranspose s := Sec.ext h
  refine ⟨(transpose t).map, ?_, (transpose t).lies⟩
  exact congrArg Sec.map ((transpose_pull t i).symm.trans ((congrArg transpose ht).trans (eta s)))

end RSTT.Simplicial.Split
