import FamilyTransfer.Lifts.Transport

/-!
# Substitution of displayed parameters

Reindexing a family along a base map and composing two family projections
both preserve strict covariant lifting. The induced transport operations
commute with the comparison maps.
-/
namespace RSTT.Simplicial.Families.Covariant
open Transfer Transfer.Double Transfer.Geometric

universe a e w r
variable {A : Double.{a}} {E : Double.{e}} {W : Double.{w}} {V : Double.{r}}
  {p : Hom E A} {x y : Hom W A} {f : Directed x y} {u : Sec p x} {v : Sec p y}

universe b
variable {B : Double.{b}} {k : Hom B A}

namespace Change

def project (p : Hom E A) (k : Hom B A) : DisplayMap (Sec.drop p k) p k :=
  ⟨(Sec.var p k).map, (Sec.var p k).lies⟩

variable {a b : Hom W B} (s : Strict p)

def lift (f : Directed a b) (u : Sec (Sec.drop p k) a) : Lift f u :=
  let l := s.lift (f.post k) ((project p k).map u)
  ⟨Sec.extend f.run (p := p) (a := k) ⟨l.run,l.lies⟩,rfl,
   Hom.ext fun z => Subtype.ext (Prod.ext
     ((Hom.at f.src z).trans (Hom.at u.lies z).symm) (Hom.at l.starts z))⟩

include s in
theorem unique {f : Directed a b} {u : Sec (Sec.drop p k) a} (l r : Lift f u) : l = r := by
  let j := (project p k).total
  have e (q : Lift f u) : p.comp (j.comp q.run) = k.comp f.run :=
    (congrArg (fun h => Hom.comp h q.run) (project p k).square).trans (congrArg k.comp q.lies)
  have h := s.determine ((e l).trans (e r).symm)
    (congrArg j.comp (l.starts.trans r.starts.symm))
  exact Lift.ext (Hom.ext fun z => Subtype.ext
    (Prod.ext (Hom.at (l.lies.trans r.lies.symm) z) (Hom.at h z)))

end Change

namespace Strict

def pullback (s : Strict p) (k : Hom B A) : Strict (Sec.drop p k) :=
  ofUniversal (Change.lift s _ _) (Change.unique s)

theorem pullback_transport (s : Strict p) {a b : Hom W B}
    (f : Directed a b) (u : Sec (Sec.drop p k) a) :
    s.transport (f.post k) ((Change.project p k).map u) =
      (Change.project p k).map ((s.pullback k).transport f u) :=
  (Change.project p k).natural (s.pullback k) s f u

end Strict

namespace Composite

variable {q : Hom A B} {a b : Hom W B} (s : Strict q) (t : Strict p)

def project (q : Hom A B) (p : Hom E A) : DisplayMap (q.comp p) q (Hom.id B) :=
  ⟨p,rfl⟩

def lift (f : Directed a b) (u : Sec (q.comp p) a) : Lift f u :=
  let v := (project q p).map u
  let l := s.trans f v
  let r := t.lift l.arrow ⟨u.map,rfl⟩
  ⟨r.run,(congrArg q.comp r.lies).trans l.lies,r.starts⟩

include s t in
theorem unique {f : Directed a b} {u : Sec (q.comp p) a} (l r : Lift f u) : l = r :=
  have h := l.starts.trans r.starts.symm
  Lift.ext (t.determine (s.determine (l.lies.trans r.lies.symm) (congrArg p.comp h)) h)

end Composite

namespace Strict

variable {q : Hom A B} {a b : Hom W B}

def total (s : Strict q) (t : Strict p) : Strict (q.comp p) :=
  ofUniversal (Composite.lift s t _ _) (Composite.unique s t)

theorem total_transport (s : Strict q) (t : Strict p) (f : Directed a b) (u : Sec (q.comp p) a) :
    ((s.total t).transport f u).map =
      (t.transport (s.trans f ((Composite.project q p).map u)).arrow ⟨u.map,rfl⟩).map :=
  congrArg (fun l => Lift.endpoint l |>.map) ((s.total t).unique (Composite.lift s t f u))

end Strict
end RSTT.Simplicial.Families.Covariant
