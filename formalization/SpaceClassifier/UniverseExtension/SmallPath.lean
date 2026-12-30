import UniverseExtension.Vertical

/-! The relative path object as two distinct pullbacks of Leibniz powers.
Both comparisons preserve the actual parameter and the entire path. -/
namespace RSTT.Simplicial.UniverseExtension.Vertical
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
universe u v
variable {E B : Double.{u}} (p : Hom E B)

def constant (D K : Double) : Hom D (Double.power K D) := curry (fst D K)

abbrev space := Sec.context (postAt interval p) (constant B interval)
abbrev projection := Sec.drop (postAt interval p) (constant B interval)
abbrev path := (Sec.var (postAt interval p) (constant B interval)).map

def ev (t : Fin 2) : Hom (space p) E :=
  (uncurry (path p)).comp (pair (.id _) ⟨fun _ => vertex t,fun _ _ _ => rfl⟩)

theorem over_base (t : Fin 2) : p.comp (ev p t) = projection p := by
  apply Hom.ext
  intro m n z
  exact (Hom.at z.property (top m n, vertex t)).trans (B.id _)

def endpoints : Hom (space p) (diagonals p) :=
  Sec.extend (ev p 0) ⟨ev p 1,(over_base p 1).trans (over_base p 0).symm⟩

def reflexivity : Hom E (space p) :=
  Sec.extend p ⟨constant E interval, Hom.ext fun x => Hom.ext fun z => p.nat z.1.1 z.1.2 x⟩

def paths : Paths p where
  H := space p
  q := endpoints p
  r := reflexivity p
  factors := Hom.ext fun z => Subtype.ext (Prod.ext (E.id z) (E.id z))

def select {m n} (z : (diagonals p).level m n) (t : Fin 2) : E.level m n :=
  if t = 0 then z.val.1 else z.val.2

theorem select_nat {k l m n} (a : Arrow k m) (b : Arrow l n)
    (z : (diagonals p).level m n) (t : Fin 2) :
    select p ((diagonals p).pull a b z) t = E.pull a b (select p z t) := by
  unfold select
  split <;> rfl

theorem select_base {m n} (z : (diagonals p).level m n) (t : Fin 2) :
    p.app (select p z t) = p.app z.val.1 := by
  unfold select
  split
  · rfl
  · exact z.property

def choose : Hom (prod (diagonals p) ends) E :=
  ⟨fun z => select p z.1 z.2,fun a b z => select_nat p a b z.1 z.2⟩

def two : Hom (diagonals p) (Extension.Parameters both p) :=
  Sec.extend ((constant B interval).comp (p.comp (Sec.drop p p)))
    ⟨curry (choose p),by
      apply Hom.ext
      intro m n z
      apply Hom.ext
      intro k l y
      exact (select_base p ((diagonals p).pull y.1.1 y.1.2 z) y.2).trans
        (p.nat y.1.1 y.1.2 z.val.1)⟩

def initial : Hom E (Extension.Parameters start p) :=
  Sec.extend ((constant B interval).comp p)
    ⟨constant E Families.one,Hom.ext fun x => Hom.ext fun y => p.nat y.1.1 y.1.2 x⟩

theorem base_eq {m n} (z : (space p).level m n) :
    z.val.1 = p.app ((ev p 0).app z) := (Hom.at (over_base p 0) z).symm

theorem pointwise {k l m n} (z : (space p).level m n) (y : (rectangle m n).level k l)
    (t : Fin 2) : z.val.2.app (y,vertex t) = E.pull y.1 y.2 ((ev p t).app z) :=
  z.val.2.nat y.1 y.2 (top m n,vertex t)

theorem select_ev {m n} (z : (space p).level m n) (t : Fin 2) :
    select p ((endpoints p).app z) t = (ev p t).app z := by
  have e : t = 0 ∨ t = 1 := (show ∀ a : Fin 2, a = 0 ∨ a = 1 by decide) t
  rcases e with rfl|rfl <;> rfl

def twoSquare : Classification (endpoints p) (Extension.display both p) where
  name := two p
  tag := path p
  comm := by
    apply Hom.ext
    intro m n z
    apply Subtype.ext; apply Prod.ext
    · exact z.property.trans (congrArg (constant B interval).app (base_eq p z))
    · apply Hom.ext
      intro k l y
      exact (pointwise p z y.1 y.2).trans
        ((congrArg (E.pull y.1.1 y.1.2) (select_ev p z y.2).symm).trans
          (select_nat _ _ _ _ _).symm)
  solve y z h := ⟨(p.app y.val.1,z),congrArg (fun a => a.val.1) h⟩
  over := by
    intro m n y z h
    have l (t : Fin 2) := (Hom.at (congrArg (fun a => a.val.2) h) (top m n,t)).trans
      (congrArg (fun w => select p w t) ((diagonals p).id y))
    exact Subtype.ext (Prod.ext (l 0) (l 1))
  tagged _ _ _ := rfl
  ext x y hx hy := Subtype.ext (Prod.ext ((base_eq p x).trans
    ((congrArg (fun w => p.app w.val.1) hx).trans (base_eq p y).symm)) hy)

def oneSquare : Classification (ev p 0) (Extension.display start p) where
  name := initial p
  tag := path p
  comm := by
    apply Hom.ext
    intro m n z
    exact Subtype.ext (Prod.ext (z.property.trans (congrArg (constant B interval).app
      (base_eq p z))) (Hom.ext fun y => pointwise p z y.1 0))
  solve y z h := ⟨(p.app y,z),congrArg (fun a => a.val.1) h⟩
  over := by
    intro m n y z h
    exact (Hom.at (congrArg (fun a => a.val.2) h) (top m n,())).trans (E.id y)
  tagged _ _ _ := rfl
  ext x y hx hy := Subtype.ext (Prod.ext ((base_eq p x).trans
    ((congrArg p.app hx).trans (base_eq p y).symm)) hy)

variable {p}

def small (S : Presentation.{v} p) : Presentation.{v} (paths p).q :=
  (twoSquare p).present (S.extension both)

theorem valid (hp : Fib p) : Valid (paths p) := by
  constructor
  · exact (hornTest _).mp ((horns_iff _).mp (horns.pull (twoSquare p)
      ((horns_iff _).mpr ((hornTest _).mpr (both_fib hp)))))
  · exact (rectangleTest _).mp ((walls_iff _).mp (walls.pull (oneSquare p)
      ((walls_iff _).mpr ((rectangleTest _).mpr (start_triv hp)))))

end RSTT.Simplicial.UniverseExtension.Vertical
