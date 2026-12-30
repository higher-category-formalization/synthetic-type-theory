import ModalSTT.Counit

/-! Change of context for elimination with either outer annotation.
The name after reindexing a locked family is only propositionally equal
to the original name composed with the underlying substitution. -/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Transfer.Reedy RSTT.Simplicial.Families RSTT.Simplicial.Split
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4800

namespace World
open Lock Rules OpenCodes.Geometry


theorem eliminate_along {X Y E B : Double.{u}} {p : Hom E B}
    (R : Introduction p) {a : Hom X B} {b : Hom Y B}
    (f : Hom Y X) (e : b = a.comp f)
    (C : Ty (Sec.context R.drop a)) (s : R.Solution C.d.p)
    (v : Val (G := live (Sec.context p a)) (C.pull (R.introAt a))) :
    Introduction.eliminate s (a:=b) (b:=C.name.comp (liftAlong R.drop f e))
        (v.pull (liftAlong p f e)) =
      (Introduction.eliminate s (a:=a) (b:=C.name) v).pull (liftAlong R.drop f e) := by
  subst b
  exact Introduction.natural s (a:=a) (b:=C.name) v f

variable {G D : World.{u}} (f : Arr G D) (T : Fam D.lock)

def raiseBox : Arr (G.extend (G.boxTy (T.pull (freeze (G:=G) (D:=D) f)))) (D.extend (D.boxTy T)) :=
  liftAlong (correction T.d).drop f (name_pull f T.name)

def raiseOuter : Arr (G.scope (G.lock.boxTy (T.pull (freeze (G:=G) (D:=D) f)))) (D.scope (D.lock.boxTy T)) :=
  liftAlong (flatMap (correction T.d).drop) f (name_pull f T.name)

theorem recBox_reindex (C : Fam (D.extend (D.boxTy T))) (v : Val (C.pull (D.includeAt T))) :
    G.recBox (T.pull (freeze (G:=G) (D:=D) f)) (C.pull (raiseBox f T)) (v.pull (raiseLocked f T)) =
      (D.recBox T C v).pull (raiseBox f T) :=
  eliminate_along (plain T.d).toIntroduction f (name_pull f T.name) C (choose (plain T.d) C.d) v

theorem recLocked_reindex (C : Fam (D.scope (D.lock.boxTy T)))
    (v : Val (C.pull (D.includeLocked T))) :
    G.recLocked (T.pull (freeze (G:=G) (D:=D) f)) (C.pull (raiseOuter f T)) (v.pull (raiseLocked f T)) =
      (D.recLocked T C v).pull (raiseOuter f T) :=
  eliminate_along (locked T.d).toIntroduction f (name_pull f T.name) C (choose (locked T.d) C.d) v

private theorem same_elimination {B E V W X : Double.{u}} {p : Hom E B} {m : Hom W V}
    {R : Introduction p} {a : Hom X B} {b c : Hom (Sec.context R.drop a) V}
    (s : R.Solution m) (x : Sec m (b.comp (R.introAt a))) (y : Sec m (c.comp (R.introAt a)))
    (e : b = c) (h : x.map = y.map) :
    (Introduction.eliminate s (a:=a) (b:=b) x).map =
      (Introduction.eliminate s (a:=a) (b:=c) y).map := by
  cases e
  cases Sec.ext h
  rfl

theorem counit_reindex :
    (G.counit (T.pull (freeze (G:=G) (D:=D) f))).map = (D.counit T).map.comp (raiseBox f T) := by
  have e := recBox_reindex f T (D.motive T) (D.variableAt T)
  refine Eq.trans ?_ (congrArg Sec.map e)
  refine same_elimination (R:=(plain T.d).toIntroduction)
    (a:=G.name (T.name.comp (freeze (G:=G) (D:=D) f)))
    (b:=(G.motive (T.pull (freeze (G:=G) (D:=D) f))).name)
    (c:=((D.motive T).pull (raiseBox f T)).name)
    (choose (plain T.d) T.d) (G.variableAt (T.pull (freeze (G:=G) (D:=D) f)))
    ((D.variableAt T).pull (raiseLocked f T)) ?_ ?_
  · exact congrArg (fun z => T.name.comp (Hom.comp z (proj (G.boxTy (T.pull (freeze (G:=G) (D:=D) f))))))
      (unit_natural f)
  · have side (H : World.{u}) (A : Fam H.lock) :
        (H.variableAt A).map =
          (OpenCodes.Geometry.forget A.d.E).comp (Sec.var (flatMap A.d.p) (H.name A.name)).map :=
      (congrArg Sec.map (H.recBox_beta A (H.motive A) (H.variableAt A))).symm.trans (H.counit_intro A)
    exact (side G _).trans (congrArg (fun z => Hom.comp z (raiseLocked f T)) (side D T).symm)

end World
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved
