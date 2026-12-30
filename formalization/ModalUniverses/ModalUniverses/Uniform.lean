import ModalUniverses.Program

/-! Naturality for a transformation varying with a parameter. The
horizontal line keeps that parameter fixed. Varying the parameter in
a different direction is permitted throughout the lift comparison. -/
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

open RSTT.Simplicial.UniverseExtension RSTT.Simplicial.Transfer.Geometric
open RSTT.Simplicial.Families.Covariant Inverse Transport
namespace Pointed

variable {P X : Double.{u+1}} (t : Hom (prod P Marked.{u}) Marked.{u})
    (ht : pointed.comp t = pointed.comp (snd P Marked))
    (p : Hom X P) (x : Hom X Marked.{u})

def transform (r : Hom X (Lines Marked.{u})) : Hom X (Lines Marked.{u}) :=
  curry (t.comp (pair (p.comp (fst X intervalObject)) (uncurry r)))

theorem evaluate (r : Hom X (Lines Marked.{u})) (i : Fin 2) :
    (atEnd _ i).comp (transform t p r) = t.comp (pair p ((atEnd _ i).comp r)) :=
  at_curry _ _

include ht in
theorem unchanged (r : Hom X (Lines Marked.{u})) :
    (postAt intervalObject pointed).comp (transform t p r) =
      (postAt intervalObject pointed).comp r := by
  let k := pair (p.comp (fst X intervalObject)) (uncurry r)
  exact (congrArg curry (congrArg (fun z => Hom.comp z k) ht)).trans
    (congrArg (postAt intervalObject pointed).comp (curry_uncurry r))

include ht in
theorem fixes : Nonempty (Relative (pointed.comp x) (t.comp (pair p x)) x) := by
  let a := pointed.comp x
  let y := t.comp (pair p x)
  have hy : pointed.comp y = a := congrArg (fun z => Hom.comp z (pair p x)) ht
  let f : Hom (total a) (total a) := (point a x rfl).comp (Inverse.proj a)
  have hf : (Inverse.proj a).comp f = Inverse.proj a := rfl
  obtain ⟨r,hr,r₀,r₁⟩ := realizing f hf x rfl
  obtain ⟨s,hs,s₀,s₁⟩ := realizing f hf y hy
  have e : (atEnd _ 0).comp (transform t p r) = (atEnd _ 0).comp s :=
    (evaluate t p r 0).trans ((congrArg (fun z => t.comp (pair p z)) r₀).trans s₀.symm)
  have h := compare ((unchanged t ht p r).trans hr) hs e
  have i : (atEnd _ 1).comp (curry (line f hf)) = a :=
    (at_curry _ _).trans (final f hf)
  have u : (atEnd _ 1).comp (transform t p r) = y :=
    (evaluate t p r 1).trans (congrArg (fun z => t.comp (pair p z))
      (r₁.trans (decode_point x rfl)))
  have v : (atEnd _ 1).comp s = x := s₁.trans (decode_point x rfl)
  rw [i,u,v] at h
  exact h

end Pointed

end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved

/-! Equality under an arbitrary parameter. Applying the relative theorem
to the generic operation gives one internal contracting section. -/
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

open RSTT.Simplicial.UniverseExtension Inverse
namespace CodesModel.Varying

variable (P : Double.{u+1})
abbrev codes := spaces.pull (terminalMap P)
abbrev forgetP := lift spaces.d.p spaces.name (terminalMap P)
abbrev values := points.pull (forgetP P)
abbrev context := (values P).total
abbrev here : TypeOver (context P) := (values P).pull (values P).projection
def first : Hom (context P) P := (codes P).projection.comp (values P).projection
def x : (here P).Value := Sec.var _ _

def pack : Hom (prod P Marked.{u}) (context P) :=
  let a : Hom (prod P Marked.{u}) (codes P).total :=
    Sec.extend (fst _ _) ⟨pointed.comp (snd _ _),rfl⟩
  Sec.extend a ⟨snd _ _,rfl⟩

def send (t : (here P).Value) : Hom (prod P Marked.{u}) Marked.{u} :=
  t.map.comp (pack P)

theorem send_over (t : (here P).Value) :
    pointed.comp (send P t) = pointed.comp (snd P Marked) :=
  congrArg (fun z => Hom.comp z (pack P)) t.lies

theorem unpack : (pack P).comp (pair (first P) (x P).map) = .id _ := by
  apply Hom.ext
  intro m n z
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl z.property)) rfl)

theorem point (t : (here P).Value) :
    Nonempty (TypeOver.identity (here P) t (x P)).Value := by
  have h := Pointed.fixes (send P t) (send_over P t) (first P) (x P).map
  have a : (send P t).comp (pair (first P) (x P).map) = t.map :=
    congrArg t.map.comp (unpack P)
  rw [a,show pointed.comp (x P).map = (here P).name from (x P).lies] at h
  obtain ⟨w⟩ := h
  exact path_of_deformation (A:=here P) t (x P) w.toDeformation w.fixed

abbrev inner := TypeOver.pi (values P) (here P)
abbrev outer := TypeOver.pi (codes P) (inner P)
def idTerm : (outer P).Value := Split.lam (Split.lam (x P))
def body (v : (outer P).Value) : (here P).Value :=
  applyAt (here P).name (applyAt (inner P).name v)

theorem eta (v : (outer P).Value) :
    Split.lam (Split.lam (body P v)) = v := by
  unfold body
  rw [piEta]
  exact piEta (b:=(inner P).name) v

theorem internal_at (v : (outer P).Value) :
    Nonempty (TypeOver.identity (outer P) v (idTerm P)).Value := by
  obtain ⟨w⟩ := point P (body P v)
  obtain ⟨z⟩ := path_lam (A:=values P) (B:=here P) (x:=body P v) (y:=x P) w
  have e := path_lam (A:=codes P) (B:=inner P) (x:=Split.lam (body P v))
    (y:=Split.lam (x P)) z
  rw [eta P v] at e
  exact e

theorem inner_eq : inner P = transformations.pull (forgetP P) :=
  TypeOver.pi_pull points atPoint (forgetP P)

theorem outer_eq : outer P = poly.pull (terminalMap P) := by
  unfold outer
  rw [inner_eq]
  exact TypeOver.pi_pull spaces transformations (terminalMap P)

private theorem lam_congr {X E B Y C : Double.{u+1}} {p : Hom E B} {q : Hom Y C}
    {a : Hom X B} {b b' : Hom (Sec.context p a) C}
    {x : Sec q b} {y : Sec q b'} (e : b = b') (h : x.map = y.map) :
    (Split.lam x).map = (Split.lam y).map := by
  cases e
  cases Sec.ext h
  rfl

theorem id_map : (idTerm P).map = (identityOp.{u}.pull (terminalMap P)).map := by
  refine Eq.trans ?_ (lam_natural (b:=transformations.name)
    (Split.lam arg) (terminalMap P))
  refine lam_congr (p:=spaces.d.p) (a:=spaces.name.comp (terminalMap P))
    (q:=transformations.d.p) (b:=(inner P).name)
    (b':=transformations.name.comp (forgetP P)) (x:=Split.lam (x P))
    (y:=(Split.lam arg).pull (forgetP P)) ?_ ?_
  · exact Split.name_pull atPoint.name (forgetP P)
  · exact lam_natural arg (forgetP P)

private theorem transportEq {D E : TypeOver P} (e : D = E)
    (x : D.Value) (y : E.Value) (h : HEq x.map y.map)
    (H : ∀ t : D.Value, Nonempty (TypeOver.identity D t x).Value) :
    ∀ t : E.Value, Nonempty (TypeOver.identity E t y).Value := by
  cases e
  have k : x = y := Sec.ext (eq_of_heq h)
  cases k
  exact H

theorem family : ∀ t : (poly.pull (terminalMap P)).Value,
    Nonempty (TypeOver.identity (poly.pull (terminalMap P)) t
      (identityOp.pull (terminalMap P))).Value :=
  transportEq P (outer_eq P) (idTerm P) (identityOp.pull (terminalMap P))
    (heq_of_eq (id_map P)) (internal_at P)

abbrev equalityType := TypeOver.pi poly.{u}
  (TypeOver.identity (poly.pull poly.projection) (Sec.var poly.d.p poly.name)
    (identityOp.pull poly.projection))

theorem lemma72 : Nonempty equalityType.{u}.Value := by
  obtain ⟨p⟩ := family poly.{u}.total (Sec.var poly.d.p poly.name)
  exact ⟨Split.lam p⟩


/-- Reversal in the same path display, by the lifting property for J. -/
private theorem reverse {B E X : Double.{u+1}} {p : Hom E B} {a : Hom X B}
    {Q : Paths p} (v : Valid Q) {s t : Sec p a} (r : Sec Q.q (endpoints s t)) :
    Nonempty (Sec Q.q (endpoints t s)) := by
  let flip : Hom (diagonals p) (diagonals p) :=
    Sec.extend (Sec.var p p).map ⟨Sec.drop p p,(Sec.var p p).lies.symm⟩
  let d := (Sec.var Q.source (Hom.id E)).map
  have e : Q.q.comp Q.r = (flip.comp (Q.q.comp d)).comp (Q.reflAt (Hom.id E)) :=
    Q.factors.trans (congrArg flip.comp Q.factors.symm)
  obtain ⟨j,_,hj⟩ := v.lift_refl (Hom.id E) v.endpoints Q.r _ e
  let u : Hom Q.H (Q.based (Hom.id E)) := Sec.extend Q.source ⟨Hom.id _,rfl⟩
  exact ⟨⟨j.comp (u.comp r.map),(congrArg (fun h => Hom.comp h (u.comp r.map)) hj).trans
    (congrArg flip.comp r.lies)⟩⟩

/-- The center is the polymorphic identity. The contracting path is
a single section over the entire object of operations. -/
theorem contractible : Nonempty (TypeOver.contractible poly.{u}).Value := by
  obtain ⟨v⟩ := lemma72.{u}
  obtain ⟨w⟩ := reverse (paths_valid poly.d)
    (s:=Sec.var poly.d.p poly.name) (t:=identityOp.pull poly.projection)
    (applyAt (endpoints (Sec.var poly.d.p poly.name) (identityOp.pull poly.projection)) v)
  exact ⟨(paths poly.d).internal ⟨identityOp,w⟩⟩

end CodesModel.Varying

end World
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved
