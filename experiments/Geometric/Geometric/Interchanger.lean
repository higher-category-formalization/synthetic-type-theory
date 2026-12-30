import Geometric.Squares

/-!
# Horizontal composition and the Gray interchanger (§6.3)

The operation takes the diagonal of a square of maps. The four legs
are the two ways to whisker. In a vertically discrete nerve the two
triangle computations yield equalities with the same composite.
-/
namespace RSTT.Simplicial.Transfer.Geometric
open Double Families
universe u v w r s t

namespace Gray
variable {A : Double.{u}} {B : Double.{v}} {C : Double.{w}}
  {F G : Hom A B} {J K : Hom B C} (β : Directed J K) (α : Directed F G)

def box : Hom (prod (prod A intervalObject) intervalObject) C :=
  β.run.comp (over α.run intervalObject)

def repeatLast (A : Double) : Hom (prod A intervalObject) (prod (prod A intervalObject) intervalObject) :=
  pair (.id _) (snd A intervalObject)

theorem bottom : (box β α).comp (pinAt _ 0) = (α.post J).run :=
  Hom.ext fun z => Hom.at β.src (α.run.app z)

theorem top : (box β α).comp (pinAt _ 1) = (α.post K).run :=
  Hom.ext fun z => Hom.at β.tgt (α.run.app z)

theorem left : (box β α).comp (over (pinAt A 0) intervalObject) = (β.pre F).run :=
  Hom.ext fun z => congrArg β.run.app (Prod.ext (Hom.at α.src z.1) rfl)

theorem right : (box β α).comp (over (pinAt A 1) intervalObject) = (β.pre G).run :=
  Hom.ext fun z => congrArg β.run.app (Prod.ext (Hom.at α.tgt z.1) rfl)

def horizontal : Directed (J.comp F) (K.comp G) where
  run := (box β α).comp (repeatLast A)
  src := (congrArg (fun g => Hom.comp g (pinAt A 0)) (bottom β α)).trans (α.post J).src
  tgt := (congrArg (fun g => Hom.comp g (pinAt A 1)) (top β α)).trans (α.post K).tgt

end Gray

namespace Nerves
variable {A : Cat.{u,v}} {B : Cat.{w,r}} {C : Cat.{s,t}}
  {F G : Hom A.object B.object} {J K : Hom B.object C.object}
  (β : Directed J K) (α : Directed F G)

theorem side_read (p : Hom intervalObject B.object) : side B (read p) = p := by
  have h : arrow B (read p) = p.app (n := 0) (Arrow.id 1) := arrow_ext rfl
  apply Hom.ext
  intro m n a
  exact (congrArg (fun x : B.String 1 => x.pull a) h).trans
    (p.nat a (constAt 0) (n := 0) (.id 1)).symm

theorem component_post (J : Hom B.object C.object) (x : A.Obj) :
    component (α.post J) x = mapMor J (component α x) :=
  (readMor J (n := 0) ((atObject α x).app (n := 0) (Arrow.id 1)) 0 1 (by decide)).symm

theorem component_pre (F : Hom A.object B.object) (x : A.Obj) :
    component (β.pre F) x = component β (mapObj F x) := by
  have e : (F.app (n := 0) ((vertex A x).app (n := 0) (.id 1))) =
      (vertex B (mapObj F x)).app (n := 0) (.id 1) := by
    apply arrow_ext
    exact (readMor F (n := 0) ((vertex A x).app (n := 0) (.id 1)) 0 1
      (by decide)).symm.trans (map_id F x)
  exact congrArg (fun y : B.String 1 =>
    (β.run.app (n := 0) (y,Arrow.id 1)).mor 0 1 (by decide)) e

/-- Evaluation of the full square before passage to components. -/
theorem box_at (x : A.Obj) :
    (Gray.box β α).comp (over (pair (vertex A x) (.id intervalObject)) intervalObject) =
      square β (component α x) := by
  unfold square
  rw [show component α x = read (atObject α x) from rfl,side_read]
  rfl

theorem horizontal_at (x : A.Obj) :
    component (Gray.horizontal β α) x = mixed β (component α x) :=
  congrArg (fun z : Hom (prod intervalObject intervalObject) C.object => Square.leg z (.id 1) (.id 1))
    (box_at β α x)

theorem gray_first (x : A.Obj) :
    C.seq (component (α.post J) x) (component (β.pre G) x) =
      component (Gray.horizontal β α) x := by
  rw [component_post,component_pre,horizontal_at,← component_tgt α x]
  exact first β _

theorem gray_second (x : A.Obj) :
    C.seq (component (β.pre F) x) (component (α.post K) x) =
      component (Gray.horizontal β α) x := by
  rw [component_post,component_pre,horizontal_at,← component_src α x]
  exact second β _

theorem gray (x : A.Obj) :
    C.seq (component (α.post J) x) (component (β.pre G) x) =
      C.seq (component (β.pre F) x) (component (α.post K) x) :=
  (gray_first β α x).trans (gray_second β α x).symm

end Nerves
end RSTT.Simplicial.Transfer.Geometric
