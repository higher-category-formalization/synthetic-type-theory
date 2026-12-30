import FamilyTransfer.NerveYoneda.Discrete

/-! Recover lifts of ordinary arrows by probing with a single parameter point. -/
namespace RSTT.Simplicial.Transfer.NerveYoneda
open Double Geometric Geometric.Nerves
universe u v r s w t

variable {C : Cat.{u,v}} {E : Cat.{r,s}} {P : Functor E C}

def unitParam : Double.{w} where
  level _ _ := ULift Unit
  pull _ _ x := x
  id _ := rfl
  comp _ _ _ _ _ := rfl

def point (x : C.Obj) : Hom unitParam.{w} C.object where
  app _ := (node C x).pull (constAt 0)
  nat _ _ _ := rfl

def line (f : C.Mor) : Hom (prod unitParam.{w} intervalObject) C.object where
  app z := (arrow C f).pull z.2
  nat _ _ _ := rfl

theorem line_start (f : C.Mor) :
    (line (C := C) f).comp (pinAt unitParam.{w} 0) = point (C.src f) := by
  apply Hom.ext
  intro m n z
  exact congrArg (fun y : C.String 0 => y.pull (constAt (m := m) 0))
    (show (arrow C f).pull (.vertex 0) = node C (C.src f) from node_ext rfl)

theorem point_over (P : Functor E C) (x : E.Obj) :
    P.onNerve.comp (point.{r,s,w} x) = point (P.obj x) := by
  apply Hom.ext
  intro m n z
  exact congrArg (fun y : C.String 0 => y.pull (constAt (m := m) 0))
    (show P.act (node E x) = node C (P.obj x) from node_ext rfl)

theorem line_over (P : Functor E C) (f : E.Mor) :
    P.onNerve.comp (line.{r,s,w} f) = line (P.mor f) :=
  Hom.ext fun z => congrArg (fun y : C.String 1 => y.pull z.2)
    (show P.act (arrow E f) = arrow C (P.mor f) from arrow_ext rfl)

def readLine (g : Hom (prod unitParam.{w} intervalObject) C.object) : C.Mor :=
  (g.app (n := 0) (ULift.up (),Arrow.id 1)).mor 0 1 (by decide)

namespace StartLift

variable (S : StartLift.{max r s, max u v, w} P.onNerve)
  (x : E.Obj) (f : C.Mor) (h : P.obj x = C.src f)

theorem compatible (h : P.obj x = C.src f) :
    P.onNerve.comp (point.{r,s,w} x) = (line f).comp (pinAt _ 0) := by
  rw [point_over, line_start, h]

def lifted (h : P.obj x = C.src f) :=
  S.lift unitParam (line f) (point x) (compatible x f h)

theorem read_src (h : P.obj x = C.src f) :
    E.src (readLine (S.lifted x f h)) = x := by
  let g := S.lifted x f h
  have eq := g.nat (.vertex 0) (.id 0) (ULift.up (),Arrow.id 1)
  have st := Hom.at (S.start _ (line f) (point x) (compatible x f h))
    (m := 0) (n := 0) (ULift.up ())
  exact ((g.app (n := 0) (ULift.up (),Arrow.id 1)).src 0 1 (by decide)).trans
    (congrArg (fun b : E.String 0 => b.obj 0) (eq.symm.trans st))

theorem read_over (h : P.obj x = C.src f) :
    P.mor (readLine (S.lifted x f h)) = f :=
  congrArg readLine (S.over _ (line f) (point x) (compatible x f h))

include S in
theorem read_unique (g k : E.Mor) (s : E.src g = E.src k) (o : P.mor g = P.mor k) :
    g = k := by
  have h := compatible.{u,v,r,s,w} (P := P) _ _ (P.src g).symm
  have hg := S.unique _ _ _ h (line g) (line_over P g) (line_start g)
  have hk := S.unique _ _ _ h (line k)
    (by rw [line_over, o]) (by rw [line_start, s])
  exact congrArg readLine (hg.trans hk.symm)

def discrete : Discrete P where
  lift x f h := readLine (S.lifted x f h)
  src := S.read_src
  over := S.read_over
  unique := S.read_unique

theorem ext {X : Double.{u}} {Y : Double.{v}} {p : Hom X Y}
    (a b : StartLift.{u,v,w} p) : a = b := by
  have e : a.lift = b.lift := by
    funext W f x h
    exact b.unique W f x h _ (a.over W f x h) (a.start W f x h)
  cases a; cases b; cases e; rfl

theorem starts_discrete : S.discrete.starts = S := ext _ _

end StartLift

theorem Discrete.ext (a b : Discrete P) : a = b := by
  have e : a.lift = b.lift := by
    funext x f h
    exact a.unique _ _ ((a.src _ _ _).trans (b.src _ _ _).symm)
      ((a.over _ _ _).trans (b.over _ _ _).symm)
  cases a; cases b; cases e; rfl

theorem Discrete.discrete_starts (L : Discrete P) :
    (Discrete.starts.{u,v,r,s,w} L).discrete = L := Discrete.ext _ _

theorem nerve_criterion (P : Functor E C) :
    Nonempty (Discrete P) ↔ Nonempty (StartLift.{max r s,max u v,w} P.onNerve) :=
  ⟨fun ⟨L⟩ => ⟨L.starts⟩, fun ⟨S⟩ => ⟨S.discrete⟩⟩

end RSTT.Simplicial.Transfer.NerveYoneda
