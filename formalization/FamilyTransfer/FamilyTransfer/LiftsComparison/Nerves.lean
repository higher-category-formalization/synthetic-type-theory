import FamilyTransfer.Lifts.Discrete
import FamilyTransfer.NerveYoneda.Recognition

/-!
# Strict covariant displays and discrete opfibrations

The display comparison uses two universe instances of parameterized
lifting. In the other direction the comparison supplies lifts at every
parameter universe.
-/
namespace RSTT.Simplicial.Families.LiftComparison
open Transfer Transfer.Double Transfer.Geometric Geometric.Nerves Transfer.NerveYoneda Covariant
universe a e w u v r s

variable {A : Double.{a}} {E : Double.{e}} {W : Double.{w}}
  {p : Hom E A} {x y : Hom W A} {f : Directed x y} {u : Sec p x}

def lift (S : StartLift.{e,a,w} p) (f : Directed x y) (u : Sec p x) : Lift f u :=
  let h := u.lies.trans f.src.symm
  ⟨S.lift W f.run u.map h, S.over W f.run u.map h, S.start W f.run u.map h⟩

theorem lift_unique (S : StartLift.{e,a,w} p) (l : Lift f u) : l = lift S f u :=
  Lift.ext (S.unique W _ _ _ l.run l.lies l.starts)

def strict (S : StartLift.{e,a,max a e} p) (T : StartLift.{e,a,e} p) : Strict p :=
  Strict.ofUniversal (lift S _ _) fun l k => (lift_unique T l).trans (lift_unique T k).symm

def starts (s : Strict p) : StartLift.{e,a,w} p where
  lift W f u h := (s.lift (x := f.comp (pinAt W 0)) (y := f.comp (pinAt W 1))
    ⟨f, rfl, rfl⟩ ⟨u,h⟩).run
  over W f u h := (s.lift (x := f.comp (pinAt W 0)) (y := f.comp (pinAt W 1))
    ⟨f, rfl, rfl⟩ ⟨u,h⟩).lies
  start W f u h := (s.lift (x := f.comp (pinAt W 0)) (y := f.comp (pinAt W 1))
    ⟨f, rfl, rfl⟩ ⟨u,h⟩).starts
  unique W f u h l j k :=
    congrArg Lift.run (s.unique (f := (⟨f, rfl, rfl⟩ :
      Directed (f.comp (pinAt W 0)) (f.comp (pinAt W 1)))) (u := ⟨u,h⟩) ⟨l,j,k⟩).symm

theorem agree (s : Strict p) (S : StartLift.{e,a,w} p) (f : Directed x y) (u : Sec p x) :
    s.lift f u = lift S f u := s.unique _

variable {C : Cat.{u,v}} {D : Cat.{r,s}} {P : Functor D C}

def onNerve (L : NerveYoneda.Discrete P) : Strict P.onNerve :=
  strict L.starts L.starts

def fromNerve (S : Strict P.onNerve) : NerveYoneda.Discrete P :=
  (starts.{max u v,max r s,0} S).discrete

theorem from_on (L : NerveYoneda.Discrete P) : fromNerve (onNerve L) = L :=
  NerveYoneda.Discrete.ext _ _

theorem on_from (S : Strict P.onNerve) : onNerve (fromNerve S) = S := by
  let T := onNerve (fromNerve S)
  have h : T.inv = S.inv := Hom.ext fun z =>
    (Hom.at S.left (T.inv.app z)).symm.trans (congrArg S.inv.app (Hom.at T.right z))
  exact (show ∀ t s : Strict P.onNerve, t.inv = s.inv → t = s by
    rintro ⟨t,_,_⟩ ⟨s,_,_⟩ e; cases e; rfl) _ _ h

theorem criterion (P : Functor D C) :
    Nonempty (NerveYoneda.Discrete P) ↔ Nonempty (Inverse (Extension.display initialFace P.onNerve)) :=
  ⟨fun ⟨L⟩ => ⟨(onNerve L).display⟩, fun ⟨s⟩ => ⟨fromNerve ((Start.compare _).transfer s)⟩⟩

theorem wall (L : NerveYoneda.Discrete P) : Wall P.onNerve := (onNerve L).wall

end RSTT.Simplicial.Families.LiftComparison
