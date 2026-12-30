import OpenReedy.Environment

/-!
# Readings at arbitrary parameters

This graph has only syntax-directed rules. In particular a reading of a
symbol requires the actual parameter map, and readings of eliminations
record the argument type even when the syntax omits it.
-/
namespace RSTT.Simplicial.Split.Open
open Ordinary Transfer Transfer.Double Families Geometry
open Tagged (Elem)
noncomputable section
universe u

variable {n m k l : Nat} {B : Stage n} {U : Stage k}
  {X W : Double.{u}} {L : Profile}

def Goes (e : Env B m X) (e' : Env U l W) (ρ : PSub sig n k) (g : Hom W X) : Prop :=
  ∃ d : BaseMap B U ρ, ((snd _ _).comp e.pts).comp g =
    (substitute d).comp ((snd _ _).comp e'.pts)

abbrev Body {I : Cube sig} {φ ψ : Shape I} (i : Shape.Inclusion theory φ ψ)
    (T : FamilyAt (prod X (geo ψ))) (b : (T.pull (Families.base X (embed i))).Value) :=
  Extension.Body (i := embed i) (p := T.d.p) (a := T.name) b

set_option maxHeartbeats 1600000 in
mutual
inductive Named (t : Table.{u} L) :
    {n m : Nat} → {B : Stage n} → {X : Double.{u}} →
    Env B m X → Ty sig n m → FamilyAt X → Prop where
  | unit : Named (@t) e .unit (Tagged.Ty.unit _)
  | symbol {n m : Nat} {B : Stage n} {X : Double.{u}} {e : Env B m X}
      {i : Nat} {R : Arity sig} (a : L[i]? = some R)
      {ρ : PSub sig R.n n} {σ : TSub sig n R.m m} {g : Hom X (t a).space}
      (p : Goes (t a).args e ρ g)
      (v : ∀ j, Eval (@t) e (σ j) (((t a).args.vars j).pull g)) :
      Named (@t) e (.symbol i ρ σ) ((t a).atMap i g)
  | path {n m : Nat} {B : Stage n} {X : Double.{u}} {e : Env B m X}
      {A a b} {T : FamilyAt X} {s r : T.Value} :
      Named (@t) e A T → Eval (@t) e a (T.elem s) → Eval (@t) e b (T.elem r) →
      Named (@t) e (.path A a b) (T.identity s r)
  | pi : Named (@t) e A T → Named (@t) (e.extend T) P Z → Named (@t) e (.pi A P) (T.pi Z)
  | sigma : Named (@t) e A T → Named (@t) (e.extend T) P Z → Named (@t) e (.sigma A P) (T.sigma Z)
  | ext {n m : Nat} {B : Stage n} {X : Double.{u}} {e : Env B m X}
      {I : Cube sig} {φ ψ : Shape I} {P a} {Z : FamilyAt (prod X (geo ψ))}
      (i : Shape.Inclusion theory φ ψ) {b : (Z.pull (Families.base X (embed i))).Value} :
      Named (@t) (e.over ψ) P Z → Eval (@t) (e.over φ) a ((Z.pull (Families.base X (embed i))).elem b) →
      Named (@t) e (.ext φ ψ P a) (Tagged.Ty.extension i Z b)

inductive Eval (t : Table.{u} L) :
    {n m : Nat} → {B : Stage n} → {X : Double.{u}} →
    Env B m X → Tm sig n m → Elem X → Prop where
  | var {n m : Nat} {B : Stage n} {X : Double.{u}} (e : Env B m X) (i : Fin m) : Eval (@t) e (.var i) (e.vars i)
  | unit {n m : Nat} {B : Stage n} {X : Double.{u}} (e : Env B m X) : Eval (@t) e .unit ((Tagged.Ty.unit X).elem (TypeOver.star X))
  | refl : Eval (@t) e x v → Eval (@t) e (.refl x) (zeroPath v)
  | elim {n m : Nat} {B : Stage n} {X : Double.{u}} {e : Env B m X}
      {A a P d} {v : Elem X} {C : FamilyAt (spoke v).total} {s} :
      Named (@t) e A v.type → Eval (@t) e a v → Named (@t) (around e v) P C →
      Eval (@t) e d ((C.pull ((paths v.d).origin v.point)).elem s) →
      Eval (@t) e (.j (.jType A a P) d) ((jResult v C).elem
        (Paths.curried (a := v.point) (C := C.name) (basedJ v.d C.d) s))
  | lam {n m : Nat} {B : Stage n} {X : Double.{u}} {e : Env B m X}
      {T : FamilyAt X} {Z : FamilyAt T.total} {x s} :
      Eval (@t) (e.extend T) x (Z.elem s) →
      Eval (@t) e (.lam x) ((T.pi Z).elem (Split.lam s))
  | app {n m : Nat} {B : Stage n} {X : Double.{u}} {e : Env B m X}
      {T : FamilyAt X} {Z : FamilyAt T.total} {f x s r} :
      Eval (@t) e f ((T.pi Z).elem s) → Eval (@t) e x (T.elem r) →
      Eval (@t) e (.app f x) ((Z.pull (graph r)).elem ((applyAt Z.name s).pull (graph r)))
  | pair {n m : Nat} {B : Stage n} {X : Double.{u}} {e : Env B m X}
      {T : FamilyAt X} {Z : FamilyAt T.total} {x y s r} :
      Eval (@t) e x (T.elem s) → Eval (@t) e y ((Z.pull (graph s)).elem r) →
      Eval (@t) e (.pair x y) ((T.sigma Z).elem (Split.tuple s r))
  | fst {n m : Nat} {B : Stage n} {X : Double.{u}} {e : Env B m X}
      {T : FamilyAt X} {Z : FamilyAt T.total} {x s} :
      Eval (@t) e x ((T.sigma Z).elem s) →
      Eval (@t) e (.fst x) (T.elem (first (b := Z.name) s))
  | snd {n m : Nat} {B : Stage n} {X : Double.{u}} {e : Env B m X}
      {T : FamilyAt X} {Z : FamilyAt T.total} {x s} :
      Eval (@t) e x ((T.sigma Z).elem s) →
      Eval (@t) e (.snd x) ((Z.pull (graph (first (b := Z.name) s))).elem (second (b := Z.name) s))
  | extLam {n m : Nat} {B : Stage n} {X : Double.{u}} {e : Env B m X}
      {I : Cube sig} {φ ψ : Shape I} (i : Shape.Inclusion theory φ ψ)
      {T : FamilyAt (prod X (geo ψ))} {b : (T.pull (Families.base X (embed i))).Value} {x} (v : Body i T b) :
      Eval (@t) (e.over ψ) x (T.elem v.sectionOn) →
      Eval (@t) e (.extLam ψ x) ((Tagged.Ty.extension i T b).elem (Extension.abstractBody v))
  | eval {n m : Nat} {B : Stage n} {X : Double.{u}} {e : Env B m X}
      {I : Cube sig} {φ ψ : Shape I} (i : Shape.Inclusion theory φ ψ)
      {T : FamilyAt (prod X (geo ψ))} {b : (T.pull (Families.base X (embed i))).Value} {x s} {r : Point sig n} (h : Typed B.cube r I) (d : Holds B (ψ.atPoint r)) :
      Eval (@t) e x ((Tagged.Ty.extension i T b).elem s) →
      Eval (@t) e (.eval x r) ((T.pull (Families.pair (.id _) (point e.pts h d))).elem
        ((Extension.openBody (p := T.d.p) (i := embed i) (a := T.name) (b := b) s).sectionOn.pull
          (Families.pair (.id _) (point e.pts h d))))
  | void {n m : Nat} {B : Stage n} {X : Double.{u}} (e : Env B m X) (w : Holds B .bot) (T : FamilyAt X) :
      Eval (@t) e .abort (T.elem (abort w e.pts T.name))
  | glue {n m : Nat} {B : Stage n} {X : Double.{u}} {e : Env B m X}
      {p q : Tope sig n} {x y} {T : FamilyAt X} (b : Branches e.pts p q T.d.p T.name) :
      Eval (@t) (e.faceAt p) x ((T.pull (inc e.pts p)).elem b.left) →
      Eval (@t) (e.faceAt q) y ((T.pull (inc e.pts q)).elem b.right) →
      Eval (@t) e (.glue p q x y) (T.elem b.glue)
end
end
end RSTT.Simplicial.Split.Open
