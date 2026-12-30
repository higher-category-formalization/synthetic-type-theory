import FamilyTransfer.NerveYoneda.Cone

/-!
# Evaluation along a contraction

The geometric proof uses only unique interval lifting. The projecting
map may be the identity (dependent Yoneda), or the coslice projection
(ordinary Yoneda). A contraction supplies the family of arrows used in
the inverse and requires its component at the chosen point to be constant.
-/
namespace RSTT.Simplicial.Transfer.NerveYoneda
open Double Geometric Geometric.Nerves
universe u v r s w t

open Families

structure Contraction {B : Double.{u}} {A : Double.{v}} (q : Hom B A) (b : Hom Families.one B) where
  run : Hom (prod B intervalObject) A
  src : run.comp (pinAt B 0) = (q.comp b).comp (Families.unique B)
  tgt : run.comp (pinAt B 1) = q
  fixed : run.comp (over b intervalObject) = (q.comp b).comp (fst Families.one intervalObject)

namespace Contraction

variable {B : Double.{u}} {A : Double.{v}} {E : Double.{w}} {p : Hom E A}
  {q : Hom B A} {b : Hom Families.one B} (K : Contraction q b)
  (S : StartLift.{w,v,u} p) (S₀ : StartLift.{w,v,0} p)

def evaluate (b : Hom Families.one B) (s : Sec p q) : Sec p (q.comp b) := s.pull b

theorem seed (a : Sec p (q.comp b)) :
    p.comp (a.map.comp (Families.unique B)) = K.run.comp (pinAt B 0) :=
  (congrArg (fun f => Hom.comp f (Families.unique B)) a.lies).trans K.src.symm

def extend (a : Sec p (q.comp b)) : Sec p q where
  map := (S.lift B K.run _ (K.seed a)).comp (pinAt B 1)
  lies := (congrArg (fun f => Hom.comp f (pinAt B 1)) (S.over _ _ _ _)).trans K.tgt

theorem extend_evaluate (s : Sec p q) (L : Contraction (Hom.id B) b)
    (h : q.comp L.run = K.run) : K.extend S (evaluate b s) = s := by
  have overK : p.comp (s.map.comp L.run) = K.run :=
    (congrArg (fun f => Hom.comp f L.run) s.lies).trans h
  have start : (s.map.comp L.run).comp (pinAt B 0) =
      (evaluate b s).map.comp (Families.unique B) :=
    congrArg (Hom.comp s.map) L.src
  have e := S.unique _ _ _ (K.seed (evaluate b s)) _ overK start
  exact Sec.ext ((congrArg (fun f => Hom.comp f (pinAt B 1)) e.symm).trans
    (congrArg (Hom.comp s.map) L.tgt))

include S₀ in
theorem lift_fixed (a : Sec p (q.comp b)) :
    (S.lift B K.run _ (K.seed a)).comp (over b intervalObject) =
      a.map.comp (fst Families.one intervalObject) := by
  let i := over b intervalObject
  let f := (q.comp b).comp (fst Families.one intervalObject)
  let l := S.lift B K.run _ (K.seed a)
  have e : p.comp a.map = f.comp (pinAt Families.one 0) := a.lies
  have h : p.comp (l.comp i) = f :=
    (congrArg (fun g => Hom.comp g i) (S.over _ _ _ (K.seed a))).trans K.fixed
  have j : (l.comp i).comp (pinAt Families.one 0) = a.map :=
    congrArg (fun g => Hom.comp g b) (S.start B K.run _ (K.seed a))
  have h' : p.comp (a.map.comp (fst Families.one intervalObject)) = f :=
    congrArg (fun g => Hom.comp g (fst Families.one intervalObject)) a.lies
  exact (S₀.unique Families.one f _ e _ h j).trans (S₀.unique Families.one f _ e _ h' rfl).symm

include S₀ in
theorem evaluate_extend (a : Sec p (q.comp b)) :
    evaluate b (K.extend S a) = a :=
  Sec.ext (congrArg (fun g => Hom.comp g (pinAt Families.one 1)) (K.lift_fixed S S₀ a))

theorem section_eta (K : Contraction (Hom.id B) b) {E : Double.{w}} {p : Hom E B}
    (S : StartLift.{w,u,u} p) (s : Sec p (Hom.id B)) :
    K.extend S (evaluate b s) = s :=
  K.extend_evaluate S s K rfl

end Contraction

variable {C : Cat.{u,v}} {F : Family.{u,v,w} C} {x : C.Obj}

def atElement (W : Double.{r}) (a : F.obj x) : Sec F.π (constant W x) where
  map := {
    app z := ⟨(constant W x).app z,a⟩
    nat := by
      intro k l m n b c z
      exact congrArg (fun t => Sigma.mk ((constant W x).app (W.pull b c z)) t)
        (F.id x a).symm }
  lies := rfl

def origin (x : C.Obj) : Hom Families.one (represent x).total :=
  (atElement (F := represent x) Families.one (Between.id x)).map

theorem cone_fixed (x : C.Obj) : (cone x).run.comp (over (origin x) intervalObject) =
    (constant Families.one x).comp (fst Families.one intervalObject) := by
  apply Hom.ext
  intro m n z
  let a := (origin x).app z.1
  have e : C.seq (C.id x) (C.id x) = C.id x := by
    simpa only [C.src_id] using C.left (C.id x)
  refine Cat.String.ext (fun i => ?_) (fun i j p => ?_)
  · change Cone.obj a z.2 i = x
    unfold Cone.obj
    split <;> rfl
  · change Cone.mor a z.2 i j p = C.id x
    unfold Cone.mor
    split
    · split
      · rfl
      · exact e
    · rfl

def coneBase (x : C.Obj) : Contraction (represent x).π (origin x) :=
  ⟨(cone x).run, (cone x).src, (cone x).tgt, cone_fixed x⟩

end RSTT.Simplicial.Transfer.NerveYoneda
