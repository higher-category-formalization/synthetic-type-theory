import ClosedGeometry.Diagrams

/-! The exponential of two closed displays, with the actual function
code used in the split model. -/
namespace RSTT.Simplicial.Split.ClosedGeometry.Pi
open Transfer Transfer.Double Families Parameter
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable (A B : TypeOver terminal.{u}) {U V : Double.{u}}
abbrev overU (A : TypeOver terminal.{u}) (U : Double.{u}) := A.pull (Split.forget U)
abbrev field (A B : TypeOver terminal.{u}) (U : Double.{u}) :=
  arrow (overU A U) (overU B U)

def decode (f : Hom U (arrow A B).total) : (field A B U).Value :=
  ⟨(fresh (arrow A B)).map.comp f, ((fresh (arrow A B)).pull f).lies.trans
    (name_pull (p:=A.d.p) (a:=A.name) (B.name.comp A.projection)
      (Split.forget U)).symm⟩

def encode (s : (field A B U).Value) : Hom U (arrow A B).total :=
  Sec.extend (Split.forget U) (p:=(arrow A B).d.p) (a:=(arrow A B).name)
    ⟨s.map,s.lies.trans (name_pull (p:=A.d.p) (a:=A.name)
      (B.name.comp A.projection) (Split.forget U))⟩

def enter (A : TypeOver terminal.{u}) (U : Double.{u}) :
    Hom (prod U A.total) (overU A U).total :=
  Sec.extend (fst _ _) ((fresh A).pull (snd _ _))

def leave (A : TypeOver terminal.{u}) (U : Double.{u}) :
    Hom (overU A U).total (prod U A.total) :=
  pair (overU A U).projection (Sec.extend (Split.forget _) (fresh (overU A U)))

def fromMap (f : Hom U (Double.power A.total B.total)) :
    Hom U (arrow A B).total :=
  encode A B (lam (p:=A.d.p) (a:=(overU A U).name)
    (b:=(overU B U).name.comp (overU A U).projection)
    ((fresh B).pull ((uncurry f).comp (leave A U))))

def toMap (f : Hom U (arrow A B).total) : Hom U (Double.power A.total B.total) :=
  curry (Sec.extend (Split.forget _) ((applyAt (p:=A.d.p) (a:=(overU A U).name)
    (q:=B.d.p) ((overU B U).name.comp (overU A U).projection) (decode A B f)).pull
      (enter A U)))

theorem natural (f : Hom U (Double.power A.total B.total)) (g : Hom V U) :
    fromMap A B (f.comp g) = (fromMap A B f).comp g := by
  let s := (fresh B).pull ((uncurry f).comp (leave A U))
  have r := lam_natural (p:=A.d.p) (a:=(overU A U).name)
    (q:=B.d.p) (b:=(overU B U).name.comp (overU A U).projection) s g
  exact Hom.ext fun z => Subtype.ext (Prod.ext rfl (Hom.at r z))

theorem right (f : Hom U (Double.power A.total B.total)) :
    toMap A B (fromMap A B f) = f := by
  let s := (fresh B).pull ((uncurry f).comp (leave A U))
  have r := piBeta (p:=A.d.p) (a:=(overU A U).name)
    (q:=B.d.p) (b:=(overU B U).name.comp (overU A U).projection) s
  unfold toMap
  refine Eq.trans (congrArg (fun b => curry (Sec.extend (Split.forget _)
      (p:=B.d.p) (a:=B.name) (Sec.pull b (enter A U)))) r) ?_
  exact curry_uncurry f

theorem left (f : Hom U (arrow A B).total) :
    fromMap A B (toMap A B f) = f := by
  have r := piEta (p:=A.d.p) (a:=(overU A U).name)
    (q:=B.d.p) (b:=(overU B U).name.comp (overU A U).projection) (decode A B f)
  unfold fromMap toMap
  rw [uncurry_curry]
  exact (congrArg (encode A B) r).trans
    (Hom.ext fun z => Subtype.ext (Prod.ext (Subsingleton.elim (α:=PUnit.{u+1}) _ _) rfl))

def exponential : Double.Equiv (arrow A B).total (Double.power A.total B.total) where
  hom := toMap A B (.id _)
  inv := fromMap A B (.id _)
  left z := Hom.at ((natural A B (.id _) (toMap A B (.id _))).symm.trans (left A B (.id _))) z
  right z := by
    have e := right A B (Hom.id _)
    have r : (toMap A B (Hom.id _)).comp (fromMap A B (Hom.id _)) =
        toMap A B (fromMap A B (Hom.id _)) := by
      have k := left A B (Hom.id _)
      let x := toMap A B (Hom.id _)
      let y := fromMap A B (Hom.id _)
      have q : fromMap A B (x.comp y) = fromMap A B (Hom.id _) :=
        (natural A B x y).trans (congrArg (fun j => Hom.comp j y) k)
      exact (right A B (x.comp y)).symm.trans (congrArg (toMap A B) q)
    exact Hom.at (r.trans e) z

end
end RSTT.Simplicial.Split.ClosedGeometry.Pi
