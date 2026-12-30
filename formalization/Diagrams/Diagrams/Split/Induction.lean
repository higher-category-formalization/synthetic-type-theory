import Diagrams.Split.Comprehension

/-!
# A single elimination problem for all motives with fixed displays

Classify the whole motive over a based path space, including its base
case. The selected filler depends only on the two displays. Reindex the
filler along the classifying map to interpret J.
-/
namespace RSTT.Simplicial.Split
open Transfer Double Families
universe u
variable {B E Y V X W : Double.{u}} {p : Hom E B}

abbrev diagonals (p : Hom E B) := Sec.context p p
def diagonal (p : Hom E B) : Hom E (diagonals p) :=
  Sec.extend (.id E) ⟨.id E,rfl⟩

structure Paths (p : Hom E B) where
  H : Double.{u}
  q : Hom H (diagonals p)
  r : Hom E H
  factors : q.comp r = diagonal p

namespace Paths
variable (P : Paths p)

def source := (Sec.drop p p).comp P.q
def target := (Sec.var p p).map.comp P.q

theorem src : P.source.comp P.r = .id E := congrArg (Sec.drop p p).comp P.factors
theorem tgt : P.target.comp P.r = .id E := congrArg (Sec.var p p).map.comp P.factors

def reflAt (a : Hom X E) : Hom X (Sec.context P.source a) :=
  Sec.extend (.id X) ⟨P.r.comp a,congrArg (fun f => Hom.comp f a) P.src⟩

theorem refl_pull (a : Hom X E) (g : Hom W X) :
    (lift P.source a g).comp (P.reflAt (a.comp g)) = (P.reflAt a).comp g := rfl

variable (m : Hom Y V)
def initial : Hom (Params P.source V) V :=
  (ev P.source V).comp (P.reflAt (proj P.source V))

abbrev Cases := Sec.context m (P.initial (V := V))
abbrev names := Sec.drop m (P.initial (V := V))
abbrev anchor := (proj P.source V).comp (P.names m)
abbrev Agenda := Sec.context P.source (P.anchor m)
def motive : Hom (P.Agenda m) V :=
  (ev P.source V).comp (lift P.source (proj P.source V) (P.names m))
abbrev datum : Sec m ((P.motive m).comp (P.reflAt (P.anchor m))) := Sec.var _ _

structure Solution where
  run : Sec m (P.motive m)
  beta : run.pull (P.reflAt (P.anchor m)) = P.datum m

variable {P m} {a : Hom X E} {b : Hom (Sec.context P.source a) V}

def classify (d : Sec m (b.comp (P.reflAt a))) : Hom X (P.Cases m) :=
  Sec.extend (encode b).map ⟨d.map, d.lies.trans
    (congrArg (fun f => Hom.comp f (P.reflAt a)) (compute b).symm)⟩

def substitution (d : Sec m (b.comp (P.reflAt a))) :
    Hom (Sec.context P.source a) (P.Agenda m) :=
  Sec.extend ((classify d).comp (Sec.drop _ _)) (Sec.var _ _)

theorem computes (d : Sec m (b.comp (P.reflAt a))) :
    (P.motive m).comp (substitution d) = b := compute b

def eliminate (j : P.Solution m) (d : Sec m (b.comp (P.reflAt a))) : Sec m b :=
  ⟨j.run.map.comp (substitution d),
   (congrArg (fun f => Hom.comp f (substitution d)) j.run.lies).trans (computes d)⟩

theorem beta (j : P.Solution m) (d : Sec m (b.comp (P.reflAt a))) :
    (eliminate j d).pull (P.reflAt a) = d :=
  Sec.ext (congrArg (fun s => s.map.comp (classify d)) j.beta)

theorem classify_pull (d : Sec m (b.comp (P.reflAt a))) (g : Hom W X) :
    classify (a := a.comp g) (b := b.comp (lift P.source a g)) (d.pull g) =
      (classify d).comp g :=
  Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at (name_pull b g) z) rfl)

theorem natural (j : P.Solution m) (d : Sec m (b.comp (P.reflAt a))) (g : Hom W X) :
    eliminate j (a := a.comp g) (b := b.comp (lift P.source a g)) (d.pull g) =
      (eliminate j d).pull (lift P.source a g) := by
  apply Sec.ext; apply Hom.ext; intro k l z
  exact congrArg j.run.map.app (Subtype.ext (Prod.ext (Hom.at (classify_pull d g) z.val.1) rfl))

theorem congruent (j : P.Solution m) {b' : Hom (Sec.context P.source a) V}
    {d : Sec m (b.comp (P.reflAt a))} {d' : Sec m (b'.comp (P.reflAt a))}
    (h : b = b') (e : d.map = d'.map) : (eliminate j d).map = (eliminate j d').map := by
  subst b'
  cases Sec.ext e
  rfl

end Paths
end RSTT.Simplicial.Split
