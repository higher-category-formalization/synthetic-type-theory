import FamilyTransfer.Lifts.Representable

/-!
# Strict Yoneda by contracting the based arrow object

For every bisimplicial set A and point a, shorten the generic arrow at
a variable endpoint by taking the minimum of the two interval coordinates.
The comparison of the endpoint construction with extension terms is
independent of any Segal assumption.
-/
namespace RSTT.Simplicial.Families.Covariant
open Transfer Transfer.Double Transfer.Geometric

universe a e w r
variable {A : Double.{a}} {E : Double.{e}} {W : Double.{w}} {V : Double.{r}}
  {p : Hom E A} {x y : Hom W A} {f : Directed x y} {u : Sec p x} {v : Sec p y}

namespace Based

def identity (a : Hom one A) : Sec (π a) a := classify (Directed.refl a)

theorem identity_line (a : Hom one A) :
    line (identity a).map = a.comp (fst one intervalObject) := uncurry_curry _

def shorten (W : Double) : Hom (prod (prod W intervalObject) intervalObject)
    (prod W intervalObject) :=
  ⟨fun z => (z.1.1, Cone.contract z.1.2 z.2), fun _ _ _ => rfl⟩

def sweep (a : Hom one A) : Hom (prod (Object a) intervalObject) A := (universal a).run

theorem cut_zero (W : Double) :
    (shorten W).comp (over (pinAt W 0) intervalObject) =
      (pinAt W 0).comp (fst W intervalObject) := Cone.fixed W 1

def contraction (a : Hom one A) :
    Directed ((identity a).map.comp (unique _)) (Hom.id (Object a)) where
  run := Sec.extend (unique _) ⟨curry ((sweep a).comp (shorten _)),
    (at_curry _ _).trans (congrArg (fun k => Hom.comp k (fst _ _)) (universal a).src)⟩
  src := by
    apply ext
    refine (curry_pre (pinAt _ 0) ((sweep a).comp (shorten _))).symm.trans ?_
    have e : ((sweep a).comp (shorten _)).comp (over (pinAt _ 0) intervalObject) =
        (a.comp (fst one intervalObject)).comp (over (unique (Object a)) intervalObject) :=
      (congrArg (sweep a).comp (cut_zero _)).trans
        (congrArg (fun k => Hom.comp k (fst _ _)) (universal a).src)
    exact (congrArg curry e).trans (curry_pre _ _)
  tgt := by
    apply ext
    refine (curry_pre (pinAt _ 1) ((sweep a).comp (shorten _))).symm.trans ?_
    refine Eq.trans ?_ (curry_uncurry (paths a))
    apply congrArg curry
    apply Hom.ext
    intro m n z
    apply congrArg (sweep a).app
    refine Prod.ext rfl (Arrow.ext ?_)
    exact fun i => (show ∀ j : Fin 2, (if j = 0 then (0 : Fin 2) else 1) = j by decide)
      ((show Arrow m 1 from z.2) i)

theorem contract_line (a : Hom one A) :
    line (contraction a).run = (sweep a).comp (shorten _) := uncurry_curry _

theorem projection (a : Hom one A) :
    (π a).comp (contraction a).run = (universal a).run :=
  congrArg (fun k => Hom.comp k (pinAt _ 1)) (contract_line a)

theorem fixed (a : Hom one A) :
    (contraction a).run.comp (over (identity a).map intervalObject) =
      (identity a).map.comp (fst one intervalObject) := by
  apply line_ext
  have h : (sweep a).comp (over (identity a).map intervalObject) =
      a.comp (fst one intervalObject) := identity_line _
  exact (congrArg (fun k => Hom.comp k (over (over (identity a).map intervalObject) intervalObject))
      (contract_line a)).trans
    ((congrArg (fun k => Hom.comp k (shorten one)) h).trans
      (congrArg (fun k => Hom.comp k (over (fst one intervalObject) intervalObject))
        (identity_line a).symm))

end Based

namespace Yoneda
open Based

universe b
variable {B : Double.{b}} {a : Hom one A} {q : Hom E B} {k : Hom (Object a) B}

def induce (s : Strict q) (u : Sec q (k.comp (identity a).map)) : Sec q k :=
  s.transport ((contraction a).post k) (u.pull (unique _))

theorem beta (s : Strict q) (u : Sec q (k.comp (identity a).map)) :
    (induce s u).pull (identity a).map = u := by
  have e : (((contraction a).post k).pre (identity a).map) =
      Directed.refl (k.comp (identity a).map) :=
    Directed.ext (congrArg k.comp (fixed a))
  exact (s.pull ((contraction a).post k) (u.pull (unique _)) (identity a).map).symm.trans
    ((congrArg (fun t => s.transport t u) e).trans (s.identity u))

theorem eta (s : Strict q) (t : Sec q k) : induce s (t.pull (identity a).map) = t :=
  s.target (f := (contraction a).post k)
    (u := (t.pull (identity a).map).pull (unique _))
    ⟨(contraction a).post t.map, congrArg (fun m => Hom.comp m (contraction a).run) t.lies⟩

/-- Specialize k to the identity for the dependent statement. -/
def dependent {q : Hom E (Object a)} (s : Strict q) (u : Sec q (identity a).map) :
    Sec q (Hom.id (Object a)) := induce (k := .id _) s u

def evaluate (t : Sec p (π a)) : Sec p a :=
  ⟨t.map.comp (identity a).map, (congrArg (fun k => Hom.comp k (identity a).map) t.lies).trans
    (identity a).lies⟩

def extend (s : Strict p) (u : Sec p a) : Sec p (π a) :=
  s.transport (universal a) (u.pull (unique _))

theorem evaluate_extend (s : Strict p) (u : Sec p a) : evaluate (extend s u) = u := by
  have h : ((universal a).pre (identity a).map).run = (Directed.refl a).run := identity_line a
  let l := s.lift (universal a) (u.pull (unique _))
  have e : l.run.comp (over (identity a).map intervalObject) = u.map.comp (fst _ _) :=
    s.determine ((congrArg (fun k => Hom.comp k (over (identity a).map intervalObject)) l.lies).trans
      (h.trans (congrArg (fun k => Hom.comp k (fst _ _)) u.lies.symm)))
      (congrArg (fun k => Hom.comp k (identity a).map) l.starts)
  exact Sec.ext (congrArg (fun k => Hom.comp k (pinAt one 1)) e)

theorem extend_evaluate (s : Strict p) (t : Sec p (π a)) : extend s (evaluate t) = t :=
  s.target (f := universal a) (u := (evaluate t).pull (unique _))
    ⟨(contraction a).post t.map,
      (congrArg (fun k => Hom.comp k (contraction a).run) t.lies).trans (projection a)⟩

theorem unique (s : Strict p) {t v : Sec p (π a)} (h : evaluate t = evaluate v) : t = v :=
  (extend_evaluate s t).symm.trans ((congrArg (extend s) h).trans (extend_evaluate s v))

/-- Compute at an arbitrary element of the actual fixed-boundary extension. -/
theorem atTerm (s : Strict p) (u : Sec p a)
    (d : Directed.Arrows (a.comp (Families.unique W)) x) :
    (extend s u).map.comp (ofTerm d).map =
      (s.transport (Directed.ofTerm d) (u.pull (Families.unique _))).map := by
  have t : ((universal a).pre (ofTerm d).map).run = (Directed.ofTerm d).run :=
    congrArg Directed.run (read_classify (Directed.ofTerm d))
  let r := s.lift (universal a) (u.pull (Families.unique _))
  let l := s.lift (Directed.ofTerm d) (u.pull (Families.unique _))
  have eq : r.run.comp (over (ofTerm d).map intervalObject) = l.run :=
    s.determine ((congrArg (fun k => Hom.comp k (over (ofTerm d).map intervalObject)) r.lies).trans
      (t.trans l.lies.symm)) ((congrArg (fun k => Hom.comp k (ofTerm d).map) r.starts).trans l.starts.symm)
  exact congrArg (fun k => Hom.comp k (pinAt W 1)) eq

end Yoneda
end RSTT.Simplicial.Families.Covariant
