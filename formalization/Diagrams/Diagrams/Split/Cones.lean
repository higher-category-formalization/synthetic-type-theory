import Diagrams.Split.Twice

/-!
# Reading the internal contraction predicate

The display is Σ c:A, Π y:A, Id(c,y). The center varies in the base
and the path may depend on the variable point.
-/
namespace RSTT.Simplicial.Split
open Transfer Double Families
universe u
variable {B E X W : Double.{u}} {p : Hom E B} {a : Hom X B}

def endpoints (s t : Sec p a) : Hom X (diagonals p) :=
  Sec.extend s.map ⟨t.map,t.lies.trans s.lies.symm⟩

def spokes (s : Sec p a) : Hom (Sec.context p a) (diagonals p) :=
  endpoints (s.pull (Sec.drop p a)) (Sec.var p a)

def cones (s : Sec p a) := (encode (spokes s)).map

theorem cones_pull (s : Sec p a) (g : Hom W X) :
    cones (s.pull g) = (cones s).comp g :=
  name_pull (spokes s) g

namespace Paths
variable (P : Paths p)

abbrev predicate := sum p (function p P.q)
abbrev code (p : Hom E B) (a : Hom X B) :=
  (encode (cones (Sec.var p a))).map

theorem code_pull (p : Hom E B) (a : Hom X B) (g : Hom W X) :
    code p (a.comp g) = (code p a).comp g := by
  apply Eq.trans _ (name_pull (cones (Sec.var p a)) g)
  exact congrArg (fun b => (encode b).map) (cones_pull (Sec.var p a) (lift p a g))

abbrev Contr (a : Hom X B) := Sec P.predicate (code p a)

structure Contraction (a : Hom X B) where
  center : Sec p a
  path : Sec P.q (spokes center)

def Contraction.pull {P : Paths p} (c : P.Contraction a) (g : Hom W X) :
    P.Contraction (a.comp g) :=
  ⟨c.center.pull g, c.path.pull (lift p a g)⟩

theorem select_center (s : Sec p a) :
    cones s = (cones (Sec.var p a)).comp (graph s) :=
  cones_pull (Sec.var p a) (graph s)

def internal (c : P.Contraction a) : P.Contr a :=
  tuple c.center ⟨(lam c.path).map,(lam c.path).lies.trans (select_center c.center)⟩

def external (s : P.Contr a) : P.Contraction a :=
  ⟨first s,applyAt (spokes (first s))
    ⟨(second s).map,(second s).lies.trans (select_center (first s)).symm⟩⟩

theorem external_internal (c : P.Contraction a) : P.external (P.internal c) = c := by
  change Contraction.mk c.center (applyAt (spokes c.center) (lam c.path)) = c
  rw [piBeta]

theorem internal_external (s : P.Contr a) : P.internal (P.external s) = s := by
  let k : Sec (function p P.q) (cones (first s)) :=
    ⟨(second s).map,(second s).lies.trans (select_center (first s)).symm⟩
  have e : (lam (P.external s).path).map = (second s).map := congrArg Sec.map (piEta k)
  apply Eq.trans _ (sumEta s)
  exact congrArg (tuple (first s)) (Sec.ext e)

theorem internal_natural (c : P.Contraction a) (g : Hom W X) :
    (P.internal (c.pull g)).map = (P.internal c).map.comp g := by
  apply Hom.ext; intro m n z
  apply Subtype.ext
  exact Prod.ext (Subtype.ext (Prod.ext (Hom.at (code_pull p a g) z) rfl))
    (Hom.at (lam_natural c.path g) z)

end Paths
end RSTT.Simplicial.Split
