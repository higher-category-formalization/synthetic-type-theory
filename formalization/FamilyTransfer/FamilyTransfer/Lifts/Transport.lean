import FamilyTransfer.Lifts.Discrete
import FamilyTransfer.Lifts.Certificates

/-!
# Strict covariant transport

The chosen endpoint computes by ordinary evaluation. A commuting square
of displays preserves transport, even when it changes the base.
-/
namespace RSTT.Simplicial.Families.Covariant
open Transfer Transfer.Double Transfer.Geometric

universe a e w r
variable {A : Double.{a}} {E : Double.{e}} {W : Double.{w}} {V : Double.{r}}
  {p : Hom E A} {x y : Hom W A} {f : Directed x y} {u : Sec p x} {v : Sec p y}

namespace Strict

theorem determine (s : Strict p) {l k : Hom (prod W intervalObject) E}
    (h : p.comp l = p.comp k) (g : l.comp (pinAt W 0) = k.comp (pinAt W 0)) : l = k := by
  let path := p.comp k
  let f : Directed (path.comp (pinAt W 0)) (path.comp (pinAt W 1)) := ⟨path,rfl,rfl⟩
  let u : Sec p (path.comp (pinAt W 0)) := ⟨k.comp (pinAt W 0),rfl⟩
  exact congrArg Lift.run ((s.unique (f := f) (u := u) ⟨l,h,g⟩).symm.trans
    (s.unique ⟨k,rfl,rfl⟩))

def transport (s : Strict p) (f : Directed x y) (u : Sec p x) : Sec p y := (s.lift f u).endpoint

def trans (s : Strict p) (f : Directed x y) (u : Sec p x) : Dhom f u (s.transport f u) :=
  (s.lift f u).arrow

theorem identity (s : Strict p) (u : Sec p x) : s.transport (.refl x) u = u :=
  congrArg Lift.endpoint (s.unique (stationary u))

theorem pull (s : Strict p) (f : Directed x y) (u : Sec p x) (g : Hom V W) :
    s.transport (f.pre g) (u.pull g) = (s.transport f u).pull g :=
  congrArg Lift.endpoint (s.natural f u g)

/-- The target of an arbitrary dependent arrow is determined by its lift. -/
theorem target (s : Strict p) (d : Dhom f u v) : s.transport f u = v :=
  congrArg Sigma.fst (s.outgoing ⟨v,d⟩)

def ofTarget (s : Strict p) (h : s.transport f u = v) : Dhom f u v := by
  cases h
  exact s.trans f u

theorem ofTarget_target (s : Strict p) (d : Dhom f u v) : s.ofTarget (s.target d) = d := by
  have h : (⟨v,s.ofTarget (s.target d)⟩ : Outgoing f u) = ⟨v,d⟩ :=
    (s.outgoing _).symm.trans (s.outgoing _)
  exact eq_of_heq (Sigma.mk.inj h).2

theorem target_ofTarget (s : Strict p) (h : s.transport f u = v) :
    s.target (s.ofTarget h) = h := rfl

theorem eval {m n : Nat} {B : Ordinary.Base theory.bare n} {G : Profile m}
    (e : Env E W B G) (w : WF B.cube B.faces) (s : Strict p) (f : Directed x y) (u : Sec p x) :
    (Certificate.code G w 1).applyTo e (s.lift f u).term.map = (s.transport f u).map :=
  Certificate.target e w s f u

end Strict

universe b d
variable {B : Double.{b}} {D : Double.{d}} {q : Hom D B} {k : Hom A B}

/-- A transformation of displayed parameters over a base map. -/
structure DisplayMap (p : Hom E A) (q : Hom D B) (k : Hom A B) where
  total : Hom E D
  square : q.comp total = k.comp p

namespace DisplayMap

def map (h : DisplayMap p q k) (u : Sec p x) : Sec q (k.comp x) :=
  ⟨h.total.comp u.map, (congrArg (fun l => Hom.comp l u.map) h.square).trans
    (congrArg k.comp u.lies)⟩

def arrow (h : DisplayMap p q k) (d : Dhom f u v) :
    Dhom (f.post k) (h.map u) (h.map v) :=
  ⟨d.arrow.post h.total, (congrArg (fun l => Hom.comp l d.arrow.run) h.square).trans
    (congrArg k.comp d.lies)⟩

theorem map_pull (h : DisplayMap p q k) (u : Sec p x) (g : Hom V W) :
    h.map (u.pull g) = (h.map u).pull g := rfl

theorem natural (h : DisplayMap p q k) (s : Strict p) (t : Strict q)
    (f : Directed x y) (u : Sec p x) :
    t.transport (f.post k) (h.map u) = h.map (s.transport f u) :=
  t.target (h.arrow (s.trans f u))

/-- Specialization to a fiberwise map over a fixed base (RS 8.17). -/
def ofSection {q : Hom D A} (h : Sec q p) : DisplayMap p q (.id A) := ⟨h.map, h.lies⟩

theorem fiberwise {q : Hom D A} (h : Sec q p) (s : Strict p) (t : Strict q)
    (f : Directed x y) (u : Sec p x) :
    t.transport f ((ofSection h).map u) = (ofSection h).map (s.transport f u) :=
  natural (ofSection h) s t f u

end DisplayMap
end RSTT.Simplicial.Families.Covariant
