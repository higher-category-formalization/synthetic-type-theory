import FamilyTransfer.Typed.Syntax
import FamilyTransfer.Typed.Diagrams

/-!
# Interpreting a typed term

The context carries the full face assignment and the ordinary variables.
The index X is an arbitrary bisimplicial object. A term denotes a natural
map defined on all generalized elements of its context.
-/
namespace RSTT.Simplicial.Families
open Ordinary Transfer Transfer.Double

universe u v w
variable {n m k : Nat} {B : Base theory.bare n} {G : Profile m}
  {a b : Kind} {I : Cube sig} {D : Shape I} {f t : Tm sig n m}
  {W : Double.{w}} {V : Double.{v}}

def Kind.obj (X : Double.{u}) : Kind → Double.{u}
  | .atom => X
  | .arr a b => Double.power (obj X a) (obj X b)
  | .diag D a => Double.power (geo D) (obj X a)

variable (X : Double.{u})

def values (G : Profile m) : Double.{u} where
  level i j := ∀ x, ((G x).obj X).level i j
  pull a b z x := ((G x).obj X).pull a b (z x)
  id z := funext fun x => ((G x).obj X).id (z x)
  comp a b c d z := funext fun x => ((G x).obj X).comp a b c d (z x)

abbrev context (B : Base theory.bare n) (G : Profile m) := prod (points B) (values X G)

def push (G : Profile m) (a : Kind) {i j} (z : (values X G).level i j)
    (y : (a.obj X).level i j) : (values X (more G a)).level i j :=
  Fin.cases y z

def extend (B : Base theory.bare n) (G : Profile m) (a : Kind) :
    Hom (prod (context X B G) (a.obj X)) (context X B (more G a)) where
  app z := (z.1.1, push X G a z.1.2 z.2)
  nat _ _ _ := Prod.ext rfl (funext fun i => by cases i using Fin.cases <;> rfl)

def extendPoint (B : Base theory.bare n) (G : Profile m) (D : Shape I) :
    Hom (prod (context X B G) (geo D)) (context X (B.over D) G) where
  app z := ((enter B D).app (z.1.1,z.2), z.1.2)
  nat i j z := Prod.ext ((enter B D).nat i j (z.1.1,z.2)) rfl

noncomputable section

def Code.interpret {n m} {B : Base theory.bare n} {G : Profile m} {t : Tm sig n m} {a : Kind}
    (d : Code B G t a) : Hom (context X B G) (a.obj X) :=
  match d with
  | .var i => ⟨fun z => z.2 i, fun _ _ _ => rfl⟩
  | .lam x => curry ((interpret x).comp (extend X _ _ _))
  | .app f x => (uncurry (interpret f)).comp (pair (.id _) (interpret x))
  | .abs x => curry ((interpret x).comp (extendPoint X _ _ _))
  | .eval x s h =>
      (uncurry (interpret x)).comp (pair (.id _) ((coordinates s h).comp (fst _ _)))
  | .paste x h => (uncurry (interpret x)).comp (pair (.id _) (h.map.comp (fst _ _)))

/-- An assignment in a context W consists of local points and ordinary
variables. Their stage actions retain both dimensions. -/
structure Env (W : Double.{w}) (B : Base theory.bare n) (G : Profile m) where
  pt : Hom W (points B)
  tm : ∀ j, Hom W ((G j).obj X)

variable {X}

namespace Env

def pack (e : Env X W B G) : Hom W (context X B G) where
  app z := (e.pt.app z, fun i => (e.tm i).app z)
  nat a b z := Prod.ext (e.pt.nat a b z) (funext fun i => (e.tm i).nat a b z)

def pull (e : Env X W B G) (σ : Hom V W) : Env X V B G :=
  ⟨e.pt.comp σ,fun j => (e.tm j).comp σ⟩

def snoc (e : Env X W B G) (a : Kind) (y : Hom W (a.obj X)) :
    Env X W B (more G a) :=
  ⟨e.pt, Fin.cases y e.tm⟩

def fresh (e : Env X W B G) (D : Shape I) :
    Env X (prod W (geo D)) (B.over D) G :=
  ⟨(enter B D).comp (over e.pt _),fun j => (e.tm j).comp (fst _ _)⟩

def withPoint (e : Env X W B G) (D : Shape I) (s : Hom W (geo D)) :
    Env X W (B.over D) G :=
  ⟨(enter B D).comp (pair e.pt s),e.tm⟩

end Env

namespace Code

def run (d : Code B G t a) (e : Env X W B G) : Hom W (a.obj X) :=
  (d.interpret X).comp e.pack

theorem natural (d : Code B G t a) (e : Env X W B G) (σ : Hom V W) :
    d.run (e.pull σ) = (d.run e).comp σ := rfl

theorem openAbs {r : Tm sig (n+1) m} (x : Code (B.over D) G r a) (e : Env X W B G) :
    (Code.abs x).run e = curry (x.run (e.fresh D)) :=
  (curry_pre e.pack ((x.interpret X).comp (extendPoint X B G D))).symm

theorem evalBeta {r : Tm sig (n+1) m} {s : Point sig n}
    (x : Code (B.over D) G r a) (hs : Typed B.cube s I) (h : Holds B (D.atPoint s))
    (e : Env X W B G) :
    (Code.eval (.abs x) hs h).run e = x.run (e.withPoint D ((coordinates hs h).comp e.pt)) := by
  change (uncurry ((Code.abs x).run e)).comp (pair (.id W) ((coordinates hs h).comp e.pt)) = _
  rw [openAbs,uncurry_curry]
  rfl

theorem appBeta {r : Tm sig n (m+1)} (d : Code B (more G a) r b)
    (x : Code B G t a) (e : Env X W B G) :
    (Code.app (.lam d) x).run e = d.run (e.snoc a (x.run e)) := by
  change ((uncurry (curry ((d.interpret X).comp (extend X B G a)))).comp
    (pair e.pack (x.run e))) = _
  rw [uncurry_curry]
  apply Hom.ext
  intro i j z
  exact congrArg (d.interpret X).app (Prod.ext rfl
    (funext fun k => by cases k using Fin.cases <;> rfl))

theorem evalEq {s t : Point sig n} (d : Code B G f (.diag D a))
    (hs : Typed B.cube s I) (ht : Typed B.cube t I) (u : Holds B (D.atPoint s))
    (v : Holds B (D.atPoint t)) (h : Holds B (.eq s t)) (e : Env X W B G) :
    (Code.eval d hs u).run e = (Code.eval d ht v).run e := by
  change (uncurry (d.run e)).comp (pair (.id W) ((coordinates hs u).comp e.pt)) =
    (uncurry (d.run e)).comp (pair (.id W) ((coordinates ht v).comp e.pt))
  rw [pointEq hs ht u v h]

end Code
end
end RSTT.Simplicial.Families
