import ClosedGeometry.Segal

/-! The parameter of a closed type need not be a terminal display.
Encode and decode actual maps into its total space with boundary. -/
namespace RSTT.Simplicial.Split.ClosedGeometry.Binder
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
open Pasting
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
variable (A : FamilyAt terminal.{u}) {U V : Double.{u}}

abbrev fam (U : Double.{u}) := A.pull (Split.forget U)
abbrev raw (x : Hom U A.total) := (fresh A.forget).map.comp x
def pointAt (x : Hom U A.total) : (fam A U).Value := (fresh A.forget).pull x
def includeAt (u : (fam A U).Value) : Hom U A.total := Sec.extend (Split.forget U) u

theorem raw_inj {x y : Hom U A.total} (h : raw A x = raw A y) : x = y :=
  Hom.ext fun u => Subtype.ext (Prod.ext (Subsingleton.elim (α:=PUnit.{u+1}) _ _) (Hom.at h u))

def elementAt (U : Double.{u}) : Hom (fam A U).total A.total :=
  includeAt A (fresh (fam A U).forget)
def assignAt (g : Hom V U) (x : Hom V A.total) : Hom V (fam A U).total :=
  Sec.extend g (pointAt A x)

variable {I : Cube sig} {D F : Shape I} (i : Shape.Inclusion theory D F)
    (b : Hom (prod U (weight D)) A.total)

abbrev extension :=
  Tagged.Ty.extension i (fam A (prod U (weight F))) (pointAt A b)
abbrev down := (extension A i b).projection

def body (g : Hom V (extension A i b).total) :
    (fam A (prod V (weight F))).Value := by
  let p := (down A i b).comp g
  have l := ((fresh (extension A i b).forget).pull g).lies
  have s := l.trans (Extension.name_pull (i:=horizontal (inclusion i))
    (a:=(fam A (prod U (weight F))).name) (pointAt A b) p).symm
  exact ⟨_,((Extension.classify _).mp s).1⟩

def readAt (g : Hom V (extension A i b).total) := includeAt A (body A i b g)

theorem wallAt (g : Hom V (extension A i b).total) :
    (readAt A i b g).comp (base V (horizontal (inclusion i))) =
      b.comp (over ((down A i b).comp g) (weight D)) := by
  let p := (down A i b).comp g
  have l := ((fresh (extension A i b).forget).pull g).lies
  apply raw_inj
  exact ((Extension.classify _).mp (l.trans (Extension.name_pull
    (i:=horizontal (inclusion i)) (a:=(fam A (prod U (weight F))).name) (pointAt A b) p).symm)).2

variable (g : Hom V U) (f : Hom (prod V (weight F)) A.total)
  (r : f.comp (base V (horizontal (inclusion i))) = b.comp (over g (weight D)))

include r in
def fillAt : Hom V (extension A i b).total := by
  refine Sec.extend g (p:=(extension A i b).d.p) (a:=(extension A i b).name)
    ⟨curry (raw A f),?_⟩
  refine Eq.trans ?_ (Extension.name_pull (i:=horizontal (inclusion i))
    (a:=(fam A (prod U (weight F))).name) (pointAt A b) g)
  apply (Extension.classify _).mpr
  rw [uncurry_curry]
  exact ⟨(pointAt A f).lies,congrArg (raw A) r⟩

theorem read_fill : readAt A i b (fillAt A i b g f r) = f :=
  raw_inj A (uncurry_curry (raw A f))

theorem injectAt {x y : Hom V (extension A i b).total}
    (p : (down A i b).comp x = (down A i b).comp y)
    (q : readAt A i b x = readAt A i b y) : x = y :=
  Family.unique (extension A i b).forget p
    (congrArg (Element.mk (extension A i b).d) (uncurry_inj (congrArg (raw A) q)))

end
end RSTT.Simplicial.Split.ClosedGeometry.Binder
