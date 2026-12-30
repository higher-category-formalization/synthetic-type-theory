import TriangulatedModel.CodeTransport
import TriangulatedModel.TruncationUnit
import TriangulatedModel.RawTrunc
import TriangulatedModel.BinaryArrows
import TriangulatedModel.RawSum
import TriangulatedModel.SplitAp
import TriangulatedModel.TinyOpen
import FlatParameters.FlatPath
import TriangulatedModel.FlatOut
import TriangulatedModel.ModalMapChange
import TriangulatedModel.RawPush
import TriangulatedModel.OpenPushout
import TriangulatedModel.IntervalTable
import TriangulatedModel.UaChange
import FlatParameters.Map
import TriangulatedModel.RussellMotive
import TriangulatedModel.FlatScope
import TriangulatedModel.BoundedPaths

/-!
# An elaboration graph for ordinary and flat-parameter terms

Use one internal Russell universe, the interpretation of syntactic
level zero. A small type carries its classified value in this universe.
Conversely a term of that universe supplies a family by decoding. This
retains the interpretation of open types depending on a type variable.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
open RSTT.LICS (Mode)
open RSTT.LICS.Mode
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
attribute [local instance] kanQuillenModelCategory

open ModeAction Scope
open FlatParameters (Env Judges)
open TT (Expr)
namespace Russell
variable {g : Env} {X : Cubes.{u+1}}

def etaTerm (A : Family X) (B : Family A.total) (f : (A.pi B).Value) :
    ((A.pi B).identity (A.lam B (A.body B f)) f).Value := by
  rw [Family.eta]
  exact (A.pi B).refl f

inductive Statement where
  | ctx {g : Env} {X : Cubes.{u+1}} (G : Frame g X)
  | ty {g : Env} {X : Cubes.{u+1}} (G : Frame g X) (a : Expr) (A : Family X) (h : A.d.Bounded)
  | tm {g : Env} {X : Cubes.{u+1}} (G : Frame g X) (x a : Expr) (A : Family X) (t : A.Value)

def Statement.judgment (j : Statement.{u}) : Prop := match j with
  | .ctx (g := g) _ => FlatParameters.Valid g
  | .ty (g := g) _ a _ _ => Judges g a (.univ 0)
  | .tm (g := g) _ x a _ _ => Judges g x a

theorem equivBound : Ua.equivDisplay.{u}.Bounded :=
  ((Universe.recognized _).mp Universe.Equivalences.hasCode).1

theorem tinyDomainBound (v w : (universeType (shapeLock.obj X)).Value) :
    (A8.domain v w).d.Bounded :=
  ((Universe.recognized _).mp A8.source_code).1

theorem tinyCodomainBound (v w : (universeType (shapeLock.obj X)).Value) :
    (A8.codomain v w).d.Bounded :=
  ((Universe.recognized _).mp A8.target_code).1

inductive Elab : Statement.{u} → Prop where
  | empty : Elab (.ctx (g := Env.empty) Scope.empty)
  | snoc {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {μ : Mode}
      {a : Expr} {A : Family ((lock μ).obj X)} {h : A.d.Bounded} :
      Elab (.ctx G) → Elab (.ty (g := g.lock μ) (G.locked μ) a A h) →
      Elab (.ctx (g := g.snoc μ a) (G.snoc μ .one A))
  | typeVar {g : Env} {X : Cubes.{u+1}} {G : Frame g X} (μ : Mode) :
      Elab (.ctx G) → Elab (.ctx (g := g.snoc μ (.univ 0))
        (G.snoc μ .one (universeType ((lock μ).obj X))))
  | locked {g : Env} {X : Cubes.{u+1}} {G : Frame g X} (μ : Mode) :
      Elab (.ctx G) → Elab (.ctx (g := g.lock μ) (G.locked μ))
  | var {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {i : Nat} {a : Expr}
      (e : g.Entry i .plain a) :
      Elab (.tm G (.var i) a (Frame.atEntry G e).type ⟨(Frame.atEntry G e).point,rfl⟩)
  | basic {g : Env} {X : Cubes.{u+1}} {G : Frame g X} (c : TT.Basic) (h : A2.Ground c) :
      Elab (.tm G (.basic c) (TT.basicType c 0) (A2.meaning X c h).type (A2.meaning X c h).term)
  | interval {g : Env} {X : Cubes.{u+1}} {G : Frame g X} :
      Elab (.ty G (.basic .interval) (A2.I X) A2.small)
  | void {g : Env} {X : Cubes.{u+1}} {G : Frame g X} :
      Elab (.ty G (.basic .empty) (A2.empty X) A2.empty_small)
  | unit {g : Env} {X : Cubes.{u+1}} {G : Frame g X} :
      Elab (.ty G (.basic .unit) (unitType X) (unitBound X))
  | star {g : Env} {X : Cubes.{u+1}} {G : Frame g X} :
      Elab (.tm G (.basic .star) (.basic .unit) (unitType X) (unitTerm X))
  | name {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a : Expr} {A : Family X}
      {h : A.d.Bounded} : Elab (.ty G a A h) →
      Elab (.tm G a (.univ 0) (universeType X) (A.classify h))
  | decode {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a : Expr} {t : (universeType X).Value} :
      Elab (.tm G a (.univ 0) (universeType X) t) →
      Elab (.ty G a (decode t) Display.decode_bounded)
  | encodeTerm {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a t : Expr}
      {A : Family X} {h : A.d.Bounded} {s : A.Value} :
      Elab (.ty G a A h) → Elab (.tm G t a A s) →
      Elab (.tm G t a (Context.decode (A.classify h)) (A.quoteTerm h s))
  | decodeTerm {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a t : Expr}
      {A : Family X} {h : A.d.Bounded} {s : (Context.decode (A.classify h)).Value} :
      Elab (.ty G a A h) → Elab (.tm G t a (Context.decode (A.classify h)) s) →
      Elab (.tm G t a A (A.unquoteTerm h s))
  | pi {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a b : Expr}
      {A : Family X} {B : Family A.total} {h : A.d.Bounded} {k : B.d.Bounded} :
      Elab (.ty G a A h) → Elab (.ty (g := g.bind a) (G.snoc .plain .one A) b B k) →
      Elab (.ty G (.bind .pi a b) (A.pi B) (h.pi k))
  | sigma {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a b : Expr}
      {A : Family X} {B : Family A.total} {h : A.d.Bounded} {k : B.d.Bounded} :
      Elab (.ty G a A h) → Elab (.ty (g := g.bind a) (G.snoc .plain .one A) b B k) →
      Elab (.ty G (.bind .sigma a b) (A.sigma B) (h.sigma k))
  | lam {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a b t : Expr}
      {A : Family X} {B : Family A.total} {h : A.d.Bounded} {v : B.Value} :
      Elab (.ty G a A h) → Elab (.tm (g := g.bind a) (G.snoc .plain .one A) t b B v) →
      Elab (.tm G (.bind .lam a t) (.bind .pi a b) (A.pi B) (A.lam B v))
  | app {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a b t x : Expr}
      {A : Family X} {B : Family A.total} {f : (A.pi B).Value} {v : A.Value} :
      Elab (.tm G t (.bind .pi a b) (A.pi B) f) → Elab (.tm G x a A v) →
      Elab (.tm G (.two .app t x) (Expr.subst 0 x b) (B.pull (A.graph v)) (A.app B f v))
  | ap {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a b f x y p : Expr}
      {A B : Family X} {v : (arrow A B).Value} {s t : A.Value} {u : (A.identity s t).Value} :
      Elab (.tm G f (Expr.fn a b) (arrow A B) v) → Elab (.tm G x a A s) →
      Elab (.tm G y a A t) → Elab (.tm G p (.two .ident x y) (A.identity s t) u) →
      Elab (.tm G (.two .ap f p) (.two .ident (.two .app f x) (.two .app f y))
        (B.identity (A.atArg B (A.body _ v) s) (A.atArg B (A.body _ v) t))
        (FunctionPath.ap A B v s t u))
  | expand {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {x y z w l r p : Expr}
      {A : Family X} {h : A.d.Bounded} {v : A.Value} :
      Elab (.ty G (.two .ident (.two .app (.bind .lam l x) z) (.two .app (.bind .lam r y) w)) A h) →
      Elab (.tm G p (.two .ident (Expr.subst 0 z x) (Expr.subst 0 w y)) A v) →
      Elab (.tm G p (.two .ident (.two .app (.bind .lam l x) z) (.two .app (.bind .lam r y) w)) A v)
  | conv {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {x a b : Expr}
      {A : Family X} {h : A.d.Bounded} {v : A.Value} :
      Elab (.tm G x a A v) → Elab (.ty G b A h) → FlatParameters.Conv a b →
      Elab (.tm G x b A v)
  | piEta {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a b t : Expr}
      {A : Family X} {B : Family A.total} {f : (A.pi B).Value} :
      Elab (.tm G t (.bind .pi a b) (A.pi B) f) →
      Elab (.tm G (.one .eta t) (.two .ident (.bind .lam a (.two .app (t.wk 0) (.var 0))) t)
        ((A.pi B).identity (A.lam B (A.body B f)) f) (etaTerm A B f))
  | pair {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a b x y : Expr}
      {A : Family X} {B : Family A.total} {h : (A.sigma B).d.Bounded}
      {v : A.Value} {w : (B.pull (A.graph v)).Value} :
      Elab (.ty G (.bind .sigma a b) (A.sigma B) h) → Elab (.tm G x a A v) →
      Elab (.tm G y (Expr.subst 0 x b) (B.pull (A.graph v)) w) →
      Elab (.tm G (.pack (.bind .sigma a b) x y) (.bind .sigma a b) (A.sigma B) (A.pack B v w))
  | fst {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a b t : Expr}
      {A : Family X} {B : Family A.total} {v : (A.sigma B).Value} :
      Elab (.tm G t (.bind .sigma a b) (A.sigma B) v) →
      Elab (.tm G (.one .fst t) a A (A.first B v))
  | snd {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a b t : Expr}
      {A : Family X} {B : Family A.total} {v : (A.sigma B).Value} :
      Elab (.tm G t (.bind .sigma a b) (A.sigma B) v) →
      Elab (.tm G (.one .snd t) (Expr.subst 0 (.one .fst t) b)
        (B.pull (A.graph (A.first B v))) (A.second B v))
  | ident {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a x y : Expr}
      {A : Family X} {h : A.d.Bounded} {v w : A.Value} :
      Elab (.ty G a A h) → Elab (.tm G x a A v) → Elab (.tm G y a A w) →
      Elab (.ty G (.two .ident x y) (A.identity v w) h.identity)
  | refl {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a x : Expr}
      {A : Family X} {v : A.Value} :
      Elab (.tm G x a A v) → Elab (.tm G (.one .refl x) (.two .ident x x) (A.identity v v) (A.refl v))
  | ind {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a x : Expr}
      {A : Family X} {h : A.d.Bounded} {v : A.Value} :
      Elab (.ty G a A h) → Elab (.tm G x a A v) →
      Elab (.tm G (.two (.ind 0) a x) (FlatParameters.indType 0 a x) (A.indType v) (A.indTerm v))
  | split {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a b x m f : Expr}
      {A : Family X} {B : Family A.total} {v : (A.sigma B).Value}
      {M : (A.sigma B).classifiers.Value} {k : (A.splitType B M).Value} :
      Elab (.tm G x (.bind .sigma a b) (A.sigma B) v) →
      Elab (.tm G m ((.bind .sigma a b : Expr).fn (.univ 0)) (A.sigma B).classifiers M) →
      Elab (.tm G f (FlatParameters.splitType a b m) (A.splitType B M) k) →
      Elab (.tm G (.two .split x f) (.two .app m x)
        ((A.splitResult B M).pull ((A.sigma B).graph v)) (A.curriedSplit B M v k))
  | equiv {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a b : Expr}
      {s t : (universeType X).Value} :
      Elab (.tm G a (.univ 0) (universeType X) s) →
      Elab (.tm G b (.univ 0) (universeType X) t) →
      Elab (.ty G (FlatParameters.equivType a b) (Ua.equiv s t) equivBound)
  | pathMap {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a b : Expr}
      {s t : (universeType X).Value} :
      Elab (.tm G a (.univ 0) (universeType X) s) →
      Elab (.tm G b (.univ 0) (universeType X) t) →
      Elab (.tm G (FlatParameters.idToEquiv 0 a b)
        ((Expr.two .ident a b).fn (FlatParameters.equivType a b)) (Ua.function s t) (Ua.idToEquiv s t))
  | ua {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a b : Expr}
      {s t : (universeType X).Value} :
      Elab (.tm G a (.univ 0) (universeType X) s) →
      Elab (.tm G b (.univ 0) (universeType X) t) →
      Elab (.tm G (FlatParameters.idToEquiv 0 a b)
        ((Expr.two .ident a b).fn (FlatParameters.equivType a b)) (Ua.function s t) (Ua.idToEquiv s t)) →
      Elab (.tm G (.two .ua a b) (FlatParameters.axiom1 0 a b) (Ua.invertible s t) (Ua.ua s t))
  | pushout {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a b c f h : Expr}
      {x y z : (universeType X).Value}
      {l : (Arrows.arr x.val y.val).Value} {r : (Arrows.arr x.val z.val).Value} :
      Elab (.tm G a (.univ 0) (universeType X) x) →
      Elab (.tm G b (.univ 0) (universeType X) y) →
      Elab (.tm G c (.univ 0) (universeType X) z) →
      Elab (.tm G f (Expr.fn a b) (Arrows.arr x.val y.val) l) →
      Elab (.tm G h (Expr.fn a c) (Arrows.arr x.val z.val) r) →
      Elab (.tm G (.two .pushout f h) (.univ 0) (universeType X)
        (OpenSpan.pushout x.val y.val z.val l r))
  | pushLeft {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a b c f h : Expr}
      {x y z : (universeType X).Value}
      {l : (Arrows.arr x.val y.val).Value} {r : (Arrows.arr x.val z.val).Value} :
      Elab (.tm G (.two .pushout f h) (.univ 0) (universeType X)
        (OpenSpan.pushout x.val y.val z.val l r)) →
      Elab (.tm G f (Expr.fn a b) (Arrows.arr x.val y.val) l) →
      Elab (.tm G h (Expr.fn a c) (Arrows.arr x.val z.val) r) →
      Elab (.tm G (.two .left f h) (Expr.fn b (.two .pushout f h))
        (Arrows.arr y.val (OpenSpan.pushout x.val y.val z.val l r).val)
        (OpenSpan.left x.val y.val z.val l r))
  | pushRight {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a b c f h : Expr}
      {x y z : (universeType X).Value}
      {l : (Arrows.arr x.val y.val).Value} {r : (Arrows.arr x.val z.val).Value} :
      Elab (.tm G (.two .pushout f h) (.univ 0) (universeType X)
        (OpenSpan.pushout x.val y.val z.val l r)) →
      Elab (.tm G f (Expr.fn a b) (Arrows.arr x.val y.val) l) →
      Elab (.tm G h (Expr.fn a c) (Arrows.arr x.val z.val) r) →
      Elab (.tm G (.two .right f h) (Expr.fn c (.two .pushout f h))
        (Arrows.arr z.val (OpenSpan.pushout x.val y.val z.val l r).val)
        (OpenSpan.right x.val y.val z.val l r))
  | trunc {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a : Expr}
      {x : (universeType X).Value} :
      Elab (.tm G a (.univ 0) (universeType X) x) →
      Elab (.tm G (.one .trunc a) (.univ 0) (universeType X)
        (Truncation.Universal.trunc x))
  | truncElim {g : Env} {X : Cubes.{u+1}} {G : Frame g X} :
      Elab (.tm G (.basic (.truncElim 0)) (TT.Induction.truncation 0 0)
        (Truncation.Universal.signature X) (Truncation.Universal.truncElim X))
  | truncFn {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a : Expr}
      {x : (universeType X).Value} :
      Elab (.tm G (RawTrunc.first a) (Expr.fn a (.one .trunc a))
        (Truncation.Universal.lhs x) (Truncation.Universal.mapTerm x)) →
      Elab (.tm G (RawTrunc.first a) (Expr.fn a (.one .trunc a))
        (Context.arrow (Context.decode x) (Context.decode (Truncation.Universal.trunc x)))
        (Truncation.Universal.unit x))
  | sum {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a b : Expr}
      {x y : (universeType X).Value} :
      Elab (.tm G a (.univ 0) (universeType X) x) →
      Elab (.tm G b (.univ 0) (universeType X) y) →
      Elab (.tm G (.two .sum a b) (.univ 0) (universeType X)
        (HomotopyPushout.Binary.Universal.sum x y))
  | sumLeftFn {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a b : Expr}
      {x y : (universeType X).Value} :
      Elab (.tm G (.one .fst (RawSum.term a b)) (Expr.fn a (.two .sum a b))
        (HomotopyPushout.Binary.Universal.lhs x y)
        (HomotopyPushout.Binary.Universal.leftTerm x y)) →
      Elab (.tm G (.one .fst (RawSum.term a b)) (Expr.fn a (.two .sum a b))
        (Context.arrow (Context.decode x) (Context.decode (HomotopyPushout.Binary.Universal.sum x y)))
        (HomotopyPushout.Binary.Universal.leftArrow x y))
  | sumRightFn {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a b : Expr}
      {x y : (universeType X).Value} :
      Elab (.tm G (.one .fst (.one .snd (RawSum.term a b))) (Expr.fn b (.two .sum a b))
        (HomotopyPushout.Binary.Universal.rhs x y)
        (HomotopyPushout.Binary.Universal.rightTerm x y)) →
      Elab (.tm G (.one .fst (.one .snd (RawSum.term a b))) (Expr.fn b (.two .sum a b))
        (Context.arrow (Context.decode y) (Context.decode (HomotopyPushout.Binary.Universal.sum x y)))
        (HomotopyPushout.Binary.Universal.rightArrow x y))
  | sumElim {g : Env} {X : Cubes.{u+1}} {G : Frame g X} :
      Elab (.tm G (.basic (.sumElim 0)) (TT.Induction.coproduct 0 0)
        (HomotopyPushout.Binary.Universal.signature X)
        (HomotopyPushout.Binary.Universal.sumElim X))
  | sumApply {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a b : Expr}
      {x y : (universeType X).Value} :
      Elab (.tm G (.basic (.sumElim 0)) (TT.Induction.coproduct 0 0)
        (HomotopyPushout.Binary.Universal.signature X)
        (HomotopyPushout.Binary.Universal.sumElim X)) →
      Elab (.tm G a (.univ 0) (universeType X) x) →
      Elab (.tm G b (.univ 0) (universeType X) y) →
      Elab (.tm G (RawSum.term a b) (RawSum.result a b)
        (HomotopyPushout.Binary.Universal.appliedType x y)
        (HomotopyPushout.Binary.Universal.applied x y))
  | pushElim {g : Env} {X : Cubes.{u+1}} {G : Frame g X} :
      Elab (.tm G (.basic (.pushElim 0)) (TT.Induction.pushout 0 0)
        (OpenSpan.primitiveType X) (OpenSpan.primitive X))
  | pushApply {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a b c f h : Expr}
      {x y z : (universeType X).Value}
      {l : (Arrows.arr x.val y.val).Value} {r : (Arrows.arr x.val z.val).Value} :
      Elab (.tm G (.basic (.pushElim 0)) (TT.Induction.pushout 0 0)
        (OpenSpan.primitiveType X) (OpenSpan.primitive X)) →
      Elab (.tm G a (.univ 0) (universeType X) x) →
      Elab (.tm G b (.univ 0) (universeType X) y) →
      Elab (.tm G c (.univ 0) (universeType X) z) →
      Elab (.tm G f (Expr.fn a b) (Arrows.arr x.val y.val) l) →
      Elab (.tm G h (Expr.fn a c) (Arrows.arr x.val z.val) r) →
      Elab (.tm G (RawPush.term a b c f h) (RawPush.result a b c f h)
        (OpenSpan.pair x.val y.val z.val l r) (OpenSpan.applied x.val y.val z.val l r))
  | flat {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a : Expr}
      {A : Family ((lock .flat).obj X)} {h : A.d.Bounded} :
      Elab (.ty (g := g.lock .flat) (G.locked .flat) a A h) →
      Elab (.ty G (.one .flat a) (Locked.smallBox .flat A h) (Locked.bounded_box .flat A.d h))
  | introFlat {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a x : Expr}
      {A : Family ((lock .flat).obj X)} {h : A.d.Bounded} {v : A.Value} :
      Elab (.ty (g := g.lock .flat) (G.locked .flat) a A h) →
      Elab (.tm (g := g.lock .flat) (G.locked .flat) x a A v) →
      Elab (.tm G (.one .introFlat x) (.one .flat a) (Locked.smallBox .flat A h)
        (Locked.introAt .flat A (Locked.boundedFactor .flat A.d h) v))
  | fromLock {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a x : Expr}
      {A : Family ((lock .flat).obj X)} {v : A.Value} :
      Elab (.tm (g := g.lock .flat) (G.locked .flat) x a A v) →
      Elab (.tm G x a (Locked.unlocked A) (substitute v ((key Locked.accessFlat).app X)))
  | out {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a x : Expr}
      {A : Family ((lock .flat).obj X)} {h : A.d.Bounded}
      {v : (Locked.smallBox .flat A h).Value} :
      Elab (.tm G x (.one .flat a) (Locked.smallBox .flat A h) v) →
      Elab (.tm G (.one .out x) a (Locked.unlocked A) (Locked.out A h v))
  | mapFlat {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a b f : Expr}
      {A B : Family ((lock .flat).obj X)} {h : A.d.Bounded} {k : B.d.Bounded}
      {v : (Locked.Mapping.fn .flat A B).Value} :
      Elab (.ty (g := g.lock .flat) (G.locked .flat) a A h) →
      Elab (.ty (g := g.lock .flat) (G.locked .flat) b B k) →
      Elab (.tm (g := g.lock .flat) (G.locked .flat) f (Expr.fn a b) (Locked.Mapping.fn .flat A B) v) →
      Elab (.tm G (.one .mapFlat f) (Expr.fn (.one .flat a) (.one .flat b))
        (Locked.Mapping.mapped .flat A B (Locked.flatDisplay A.d h) (Locked.flatDisplay B.d k))
        (Locked.Mapping.action .flat A B (Locked.flatDisplay A.d h) (Locked.flatDisplay B.d k) v))
  | flatPaths {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a x y : Expr}
      {A : Family ((lock .flat).obj X)} {h : A.d.Bounded} {v w : A.Value} :
      Elab (.ty (g := g.lock .flat) (G.locked .flat) a A h) →
      Elab (.tm (g := g.lock .flat) (G.locked .flat) x a A v) →
      Elab (.tm (g := g.lock .flat) (G.locked .flat) y a A w) →
      Elab (.tm G (FlatParameters.pathMap 0 a x y)
        (Expr.fn (FlatParameters.pathSource x y) (FlatParameters.pathTarget x y))
        (Locked.flatFunction A h v w) (Locked.flatPathMap A h v w))
  | flatId {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a x y : Expr}
      {A : Family ((lock .flat).obj X)} {h : A.d.Bounded} {v w : A.Value} :
      Elab (.ty (g := g.lock .flat) (G.locked .flat) a A h) →
      Elab (.tm (g := g.lock .flat) (G.locked .flat) x a A v) →
      Elab (.tm (g := g.lock .flat) (G.locked .flat) y a A w) →
      Elab (.tm G (FlatParameters.pathMap 0 a x y)
        (Expr.fn (FlatParameters.pathSource x y) (FlatParameters.pathTarget x y))
        (Locked.flatFunction A h v w) (Locked.flatPathMap A h v w)) →
      Elab (.tm G (.two .flatId x y) (FlatParameters.axiom3 0 a x y)
        (Locked.smallIsEquiv .flat A h v w) (Locked.smallAxiom3 .flat A h v w))
  | reprT {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a : Expr}
      {v : (universeType (shapeLock.obj X)).Value} :
      Elab (.tm (g := g.lock .flat) (G.locked .flat) a (.univ 0)
        (universeType (shapeLock.obj X)) v) →
      Elab (.ty G (.one .repr a) (A8.repr v) A8.small)
  | eps {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a : Expr}
      {v : (universeType (shapeLock.obj X)).Value} :
      Elab (.tm (g := g.lock .flat) (G.locked .flat) a (.univ 0)
        (universeType (shapeLock.obj X)) v) →
      Elab (.tm G (.one .eps a) (Expr.fn (Expr.power (.one .repr a)) a)
        (A8.epsType v) (A8.eps v))
  | tinyDomain {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a b : Expr}
      {v w : (universeType (shapeLock.obj X)).Value} :
      Elab (.tm (g := g.lock .flat) (G.locked .flat) a (.univ 0)
        (universeType (shapeLock.obj X)) v) →
      Elab (.tm (g := g.lock .flat) (G.locked .flat) b (.univ 0)
        (universeType (shapeLock.obj X)) w) →
      Elab (.ty (g := g.lock .flat) (G.locked .flat) (Expr.fn b (.one .repr a))
        (A8.domain v w) (tinyDomainBound v w))
  | tinyCodomain {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a b : Expr}
      {v w : (universeType (shapeLock.obj X)).Value} :
      Elab (.tm (g := g.lock .flat) (G.locked .flat) a (.univ 0)
        (universeType (shapeLock.obj X)) v) →
      Elab (.tm (g := g.lock .flat) (G.locked .flat) b (.univ 0)
        (universeType (shapeLock.obj X)) w) →
      Elab (.ty (g := g.lock .flat) (G.locked .flat) (Expr.fn (Expr.power b) a)
        (A8.codomain v w) (tinyCodomainBound v w))
  | tinyUnderlying {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a b : Expr}
      {v w : (universeType (shapeLock.obj X)).Value} :
      Elab (.tm (g := g.lock .flat) (G.locked .flat) a (.univ 0)
        (universeType (shapeLock.obj X)) v) →
      Elab (.tm (g := g.lock .flat) (G.locked .flat) b (.univ 0)
        (universeType (shapeLock.obj X)) w) →
      Elab (.tm (g := g.lock .flat) (G.locked .flat) (FlatParameters.underlying a b)
        (Expr.fn (Expr.fn b (.one .repr a)) (Expr.fn (Expr.power b) a))
        (arrow (A8.domain v w) (A8.codomain v w)) (A8.underlying v w))
  | tinyType {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a b : Expr}
      {v w : (universeType (shapeLock.obj X)).Value} :
      Elab (.tm (g := g.lock .flat) (G.locked .flat) a (.univ 0)
        (universeType (shapeLock.obj X)) v) →
      Elab (.tm (g := g.lock .flat) (G.locked .flat) b (.univ 0)
        (universeType (shapeLock.obj X)) w) →
      Elab (.tm G (FlatParameters.action a b)
        (Expr.fn (FlatParameters.source a b) (FlatParameters.target a b))
        (arrow (A8.sourceBox v w) (A8.targetBox v w)) (A8.action v w)) →
      Elab (.ty G (FlatParameters.axiom8 a b) (A8.equivalence v w) (A8.small_equivalence v w))
  | tiny {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {a b : Expr}
      {v w : (universeType (shapeLock.obj X)).Value} :
      Elab (.tm (g := g.lock .flat) (G.locked .flat) a (.univ 0)
        (universeType (shapeLock.obj X)) v) →
      Elab (.tm (g := g.lock .flat) (G.locked .flat) b (.univ 0)
        (universeType (shapeLock.obj X)) w) →
      Elab (.tm G (FlatParameters.action a b)
        (Expr.fn (FlatParameters.source a b) (FlatParameters.target a b))
        (arrow (A8.sourceBox v w) (A8.targetBox v w)) (A8.action v w)) →
      Elab (.tm G (.two .tiny a b) (FlatParameters.axiom8 a b)
        (A8.equivalence v w) (A8.witness v w))
  | letFlat {g : Env} {X : Cubes.{u+1}} {G : Frame g X} {ν : Mode} (j : Cell ν .plain)
      {a b t x : Expr} {A : Family ((lock .flat).obj ((lock ν).obj X))} {h : A.d.Bounded}
      {M : Family (Locked.total ν (Locked.smallBox .flat A h))} {k : M.d.Bounded}
      {v : (Locked.smallBox .flat A h).Value}
      {w : (M.pull (Locked.branch ν .flat A (Locked.boundedFactor .flat A.d h))).Value} :
      Elab (.ty (g := (g.lock ν).lock .flat) ((G.locked ν).locked .flat) a A h) →
      Elab (.ty (g := g.snoc ν (.one .flat a)) (G.snoc ν .one (Locked.smallBox .flat A h)) b M k) →
      Elab (.tm (g := g.snoc (ν ⋆ .flat) a)
        (G.snoc (ν ⋆ .flat) .one (Locked.combined ν .flat A)) t (FlatParameters.branch b)
        (M.pull (Locked.branch ν .flat A (Locked.boundedFactor .flat A.d h))) w) →
      Elab (.tm (g := g.lock ν) (G.locked ν) x (.one .flat a) (Locked.smallBox .flat A h) v) →
      Elab (.tm G (.bind .letFlat x t) (Expr.subst 0 x b) (M.pull (Locked.graph ν _ v))
        (Locked.letMod ν .flat A (Locked.boundedFactor .flat A.d h) M w v))

theorem Elab.forget {j : Statement.{u}} (d : Elab j) : j.judgment := by
  induction d <;> simp only [Statement.judgment] at *
  case empty => exact .empty
  case snoc e a => exact .snoc e a
  case typeVar e => exact .snoc e (.typeU 0)
  case locked e => exact .lock e _
  case var e => exact .var e
  case basic c _ => exact .basic c
  case interval => exact .basic .interval
  case void => exact .basic .empty
  case unit => exact .basic .unit
  case star => exact .basic .star
  case name e | decode e => exact e
  case encodeTerm _ e | decodeTerm _ e => exact e
  case pi a b => exact .pi a b
  case sigma a b => exact .sigma a b
  case lam a t => exact .lam a t
  case app f x => exact .app f x
  case ap f x y p => exact .ap f x y p
  case expand a p => exact .expand a p
  case conv x b => exact .conv x b (by assumption)
  case piEta e => exact .piEta e
  case pair c x y => exact .pack c x y
  case fst e => exact .fst e
  case snd e => exact .snd e
  case ident a x y => exact .ident a x y
  case refl e => exact .refl e
  case ind a e => exact .ind 0 a e
  case split x m f => exact .split x m f
  case equiv a b => exact FlatParameters.Canonical.equivTyped a b
  case pathMap a b => exact FlatParameters.Canonical.typed a b
  case ua a b f => exact .ua a b f
  case pushout a b c f h => exact .pushout a b c f h
  case pushLeft t f h => exact .left t f h
  case pushRight t f h => exact .right t f h
  case trunc a => exact .trunc a
  case truncElim => exact .basic (.truncElim 0)
  case truncFn e => exact e
  case sum a b => exact .sum a b
  case sumLeftFn e | sumRightFn e => exact e
  case sumElim => exact .basic (.sumElim 0)
  case sumApply p a b => exact RawSum.sum_app p a b
  case pushElim => exact .basic (.pushElim 0)
  case pushApply p a b c f h => exact RawPush.push_app p a b c f h
  case flat e => exact .flat e
  case introFlat _ x => exact .introFlat x
  case fromLock x => exact FlatParameters.Judges.fromLock x
  case out x => exact .out x
  case mapFlat _ _ f => exact .mapFlat f
  case flatPaths a x y => exact FlatParameters.pathMapTyped a x y
  case flatId a x y _ => exact .flatId a x y
  case reprT a => exact .reprT a
  case eps a => exact .eps a
  case tinyDomain a b => exact FlatParameters.Judges.fn b (.reprT (FlatParameters.Judges.again a))
  case tinyCodomain a b => exact FlatParameters.Judges.fn (FlatParameters.Judges.power b) a
  case tinyUnderlying a b => exact FlatParameters.ordinaryAction (FlatParameters.Judges.again a) b
  case tinyType a b _ => exact FlatParameters.axiom8Typed a b
  case tiny a b _ => exact .tiny a b
  case letFlat a b t x =>
    rw [Env.lock_lock] at a
    exact .letFlat (by assumption) a b t x

end Russell
end RSTT.Triangulated.Context
