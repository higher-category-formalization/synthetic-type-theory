import OpenReedy.Equations
import ReedyModel.Relative
import Foundation.RSTT.Ordinary.Derived.Identity.Relative

/-!
# Interpreting weak relative function extensionality

The type of RS 4.6 is an ordinary arrow. Its domain is the empty-boundary
shape product of the family of contractions. Its codomain is a contraction
of the extension type with the prescribed boundary. This module identifies
the actual reading of that type and supplies a semantic section. No term
constructor is added to the syntax.
-/
namespace RSTT.Simplicial.Split.Open
open Ordinary Transfer Transfer.Double Families Geometry
open Tagged (Elem)
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable {L : Profile} {t : Table.{u} L}
  {n m : Nat} {B : Stage n} {X W : Double.{u}} {e : Env B m X}
  {I : Cube sig} {φ ψ : Shape I}

namespace Relative

/-- The split display of a center and a family of paths from it. -/
def contr (T : FamilyAt X) : FamilyAt X :=
  ⟨.sigma T.tag (.pi T.tag (.identity T.tag)),Paths.code T.d.p T.name⟩

theorem contr_name {A T} (h : WF B.cube B.faces) (x : Named (@t) e A T) :
    Named (@t) e A.isContr (contr T) := by
  let Z := T.pull T.projection
  let u : Z.Value := Sec.var T.d.p T.name
  have y := x.shift h T
  have z := y.shift h Z
  have c : Named (@t) ((e.extend T).extend Z)
      ((A.sub .shift).fromPoint (.var 0))
      ((Z.pull Z.projection).identity (u.pull Z.projection) (Sec.var Z.d.p Z.name)) :=
    .path z (Eval.var _ (Fin.succ 0)) (Eval.var _ 0)
  exact Named.sigma x (Named.pi y c)

variable (i : Shape.Inclusion theory φ ψ)
  (T : FamilyAt (prod X (geo ψ))) (b : (T.pull (Families.base X (embed i))).Value)

def premise : FamilyAt X :=
  let j := Shape.Inclusion.ofEmpty (T := theory) ψ
  Tagged.Ty.extension j (contr T) (initialSection _)

def formula : FamilyAt X :=
  (premise T).pi ((contr (Tagged.Ty.extension i T b)).pull (premise T).projection)

def section46 : (formula i T b).Value :=
  axiom46 i (a := T.name) T.d.ok (paths_valid T.d)
    (paths_valid (Tagged.Ty.extension i T b).d) b

def witness : Elem X := (formula i T b).elem (section46 i T b)

theorem witness_pull (g : Hom W X) :
    (witness i T b).pull g =
      witness i (T.pull (over g (geo ψ))) (b.pull (over g (geo φ))) :=
  congrArg (Elem.mk (formula i T b).tag)
    (axiom46_pull i (a := T.name) T.d.ok (paths_valid T.d)
      (paths_valid (Tagged.Ty.extension i T b).d) b g).symm

variable {A : Ty sig (n+1) m} {a : Tm sig (n+1) m}

theorem premise_name (h : WF B.cube B.faces) (x : Named (@t) (e.over ψ) A T) :
    Named (@t) e (.shapePi ψ A.isContr) (premise T) := by
  let j := Shape.Inclusion.ofEmpty (T := theory) ψ
  have w : Holds (B.over (.empty I)) .bot := genericMember (B := B) h (.empty I)
  let U := (contr T).pull (Families.base X (embed j))
  have r := contr_name (BaseMap.enter (B := B) h ψ).wf x
  have v : Eval (@t) (e.over (.empty I)) .abort (U.elem (initialSection (q := U.d.p) U.name)) := by
    rw [Geometry.empty w (e.over (.empty I)).pts (initialSection _)
      (Geometry.abort w (e.over (.empty I)).pts U.name)]
    exact Eval.void _ _ _
  exact Named.ext j r v

theorem formula_name (h : WF B.cube B.faces)
    (x : Named (@t) (e.over ψ) A T)
    (y : Eval (@t) (e.over φ) a ((T.pull (Families.base X (embed i))).elem b)) :
    Named (@t) e (.relativeFunext φ ψ A a) (formula i T b) :=
  .pi (premise_name T h x) ((contr_name h (.ext i x y)).shift h (premise T))

/-- The semantic witness is selected from concrete readings of the family
and boundary. No particular choice of their deriving trees is required. -/
def Realizes (t : Table.{u} L) (e : Env B m X) (φ ψ : Shape I)
    (A : Ty sig (n+1) m) (a : Tm sig (n+1) m) (z : Elem X) : Prop :=
  ∃ (i : Shape.Inclusion theory φ ψ) (T : FamilyAt (prod X (geo ψ)))
    (b : (T.pull (Families.base X (embed i))).Value),
    Named (@t) (e.over ψ) A T ∧
    Eval (@t) (e.over φ) a ((T.pull (Families.base X (embed i))).elem b) ∧
    z = witness i T b

variable {z y : Elem X} {D : Base (language L) n} {Γ : Ctx sig n m}

theorem Realizes.named (r : Realizes (@t) e φ ψ A a z) (h : WF B.cube B.faces) :
    Named (@t) e (.relativeFunext φ ψ A a) z.type := by
  obtain ⟨i,T,b,x,y,rfl⟩ := r
  exact (formula_name i T b h x y).atElem (section46 i T b)

theorem Realizes.unique (r : Realizes (@t) e φ ψ A a z)
    (s : Realizes (@t) e φ ψ A a y) (h : WF B.cube B.faces)
    (d : ExtensionData D Γ φ ψ A a) : z = y := by
  obtain ⟨i,T,b,x,u,rfl⟩ := r
  obtain ⟨j,U,c,w,v,rfl⟩ := s
  cases x.agree w (BaseMap.enter (B := B) h ψ).wf d.family
  have k : b = c := u.values v (BaseMap.enter (B := B) h φ).wf d.boundary
  cases k
  rfl

theorem Realizes.pull (r : Realizes (@t) e φ ψ A a z)
    {k l : Nat} {C : Stage k} {e' : Env C l W}
    {ρ : PSub sig n k} {σ : TSub sig k m l} {g : Hom W X}
    (p : Reindexes (@t) e e' ρ σ g) :
    Realizes (@t) e' φ ψ ((A.ps (.lift ρ)).sub (.ps .weaken σ))
      ((a.ps (.lift ρ)).sub (.ps .weaken σ)) (z.pull g) := by
  obtain ⟨i,T,b,x,y,rfl⟩ := r
  exact ⟨i,T.pull (over g _),b.pull (over g _),x.action (p.over ψ),
    y.action (p.over φ),witness_pull i T b g⟩

end Relative

namespace Model
open Classifying

variable (M : Model.{u} L) {Γ Δ : Context (language L)}
  {A : Ty sig (Γ.n+1) Γ.m} {a : Tm sig (Γ.n+1) Γ.m}
  (d : ExtensionData Γ.base Γ.tel φ ψ A a)

def relativeCode (d : ExtensionData Γ.base Γ.tel φ ψ A a) : Code Γ :=
  ⟨_,d.relativeFunext⟩

/-- Pull back the actual extension data along a simultaneous substitution. -/
def relativeData (d : ExtensionData Γ.base Γ.tel φ ψ A a) (f : Classifying.Arrow Δ Γ) :
    ExtensionData Δ.base Δ.tel φ ψ
      ((A.ps (.lift f.map.points)).sub (.ps .weaken f.map.terms))
      ((a.ps (.lift f.map.points)).sub (.ps .weaken f.map.terms)) :=
  Derivation.openExt (d.form.reindex f.ok)

include d in
theorem relativeExists :
    ∃! z, Relative.Realizes (@M.table) (M.env Γ) φ ψ A a z := by
  obtain ⟨T,w⟩ := (M.result d.form).2 (M.legal Γ)
  cases w with
  | @ext _ _ _ _ _ _ _ _ _ _ U i b x y =>
    have k : Relative.Realizes (@M.table) (M.env Γ) φ ψ A a (Relative.witness i U b) :=
      ⟨i,U,b,x,y,rfl⟩
    exact ⟨_,k,fun z r => r.unique k Γ.wf.wf d⟩

def axiom46 (d : ExtensionData Γ.base Γ.tel φ ψ A a) : Elem (M.space Γ) :=
  (M.relativeExists d).exists.choose

theorem axiom46_read :
    Relative.Realizes (@M.table) (M.env Γ) φ ψ A a (M.axiom46 d) :=
  (M.relativeExists d).exists.choose_spec

theorem axiom46_type : (M.axiom46 d).type = M.typeAt (relativeCode d) :=
  ((M.axiom46_read d).named Γ.wf.wf).agree (M.typeName (relativeCode d))
    Γ.wf.wf d.relativeFunext

/-- A section in the actual family read by the model. -/
def axiom46Section (d : ExtensionData Γ.base Γ.tel φ ψ A a) :
    (M.typeAt (relativeCode d)).Value :=
  (M.axiom46 d).asValue (M.axiom46_type d)

theorem axiom46_coordinates : (M.axiom46 d).forget.type = M.coords.ty (relativeCode d) :=
  congrArg Tagged.Ty.forget (M.axiom46_type d)

theorem axiom46_pull (f : Classifying.Arrow Δ Γ) {g} (p : M.coords.Matches f g) :
    (M.axiom46 d).pull g = M.axiom46 (relativeData d f) :=
  ((M.axiom46_read d).pull (M.move f p)).unique (M.axiom46_read (relativeData d f))
    Δ.wf.wf (relativeData d f)

theorem axiom46_natural (f : Classifying.Arrow Δ Γ) :
    (M.axiom46 d).pull (M.basic.eval f) = M.axiom46 (relativeData d f) :=
  M.axiom46_pull d f (M.basic.computes f)

/-- Judgmentally equal extension types supply the same chosen witness.
This also handles changes of inclusion evidence or typing tree. -/
theorem axiom46_congr {C : Ty sig (Γ.n+1) Γ.m} {b : Tm sig (Γ.n+1) Γ.m}
    (d' : ExtensionData Γ.base Γ.tel φ ψ C b)
    (p : TyEq Γ.base Γ.tel (.ext φ ψ A a) (.ext φ ψ C b)) :
    M.axiom46 d = M.axiom46 d' := by
  obtain ⟨i,T,r,x,y,q⟩ := M.axiom46_read d
  obtain ⟨j,U,s,x',y',q'⟩ := M.axiom46_read d'
  obtain ⟨V,w,z⟩ := (M.result p).2 (M.legal Γ)
  have e := (Named.ext i x y).agree w Γ.wf.wf d.form
  have g := (Named.ext j x' y').agree z Γ.wf.wf d'.form
  obtain ⟨rfl,k⟩ := Tagged.Ty.extension_inj (e.trans g.symm)
  obtain rfl := eq_of_heq k
  exact q.trans q'.symm

theorem relativeCode_pull (f : Classifying.Arrow Δ Γ) :
    ((relativeCode d).pull f).expr = (relativeCode (relativeData d f)).expr := by
  have j : (Ty.relativeFunext φ ψ A a).ps f.map.points =
      Ty.relativeFunext φ ψ (A.ps (.lift f.map.points)) (a.ps (.lift f.map.points)) := by
    simp only [Ty.relativeFunext, Ty.arrow, Ty.shapePi, Ty.isContr, Ty.cone, Ty.fromPoint,
      Ty.ps, Tm.ps, Ty.mixed, Tm.mixed]
    rfl
  change ((Ty.relativeFunext φ ψ A a).ps f.map.points).sub f.map.terms = _
  rw [j,Ty.relativeFunext_sub]
  rfl

/-- The section in the classifier of the actual quotient code. -/
def relativeTerm (d : ExtensionData Γ.base Γ.tel φ ψ A a) :
    Split.model.At (M.equations.laws.functor.classifier
      (X := Γ) (Quotient.mk _ (relativeCode d))).code :=
  ⟨(M.axiom46 d).forget,M.axiom46_coordinates d⟩

theorem relativeTerm_pull (f : Classifying.Arrow Δ Γ) :
    Split.model.subTm (M.relativeTerm d).val
      (M.realization.map (X := Δ) (Y := Γ) (Quotient.mk _ f)) =
      (M.relativeTerm (relativeData d f)).val :=
  congrArg Tagged.Elem.forget (M.axiom46_natural d f)

/-- Interpret an ordinary variable of the premise type by the semantic
section. This is the environment for a derivation assuming this instance
of 4.6, including derivations with a dependent conclusion. -/
def with46 (d : ExtensionData Γ.base Γ.tel φ ψ A a) :
    Env (stage Γ.base) (Γ.m+1) (M.space Γ) :=
  ((M.env Γ).extend (M.typeAt (relativeCode d))).pull (graph (M.axiom46Section d))

theorem with46_newest : (M.with46 d).vars 0 = M.axiom46 d :=
  (M.axiom46 d).recover (M.axiom46_type d)

theorem with46_older (i : Fin Γ.m) : (M.with46 d).vars i.succ = (M.env Γ).vars i := rfl

theorem with46_legal :
    Legal (@M.table) (Γ.tel.snoc (.relativeFunext φ ψ A a)) (M.with46 d) := by
  let F := M.typeAt (relativeCode d)
  have r : Reindexes (@M.table) ((M.env Γ).extend F) (M.with46 d) Point.var Tm.var
      (graph (M.axiom46Section d)) := ⟨⟨.id Γ.wf.wf,rfl⟩,fun i => Eval.var _ i⟩
  intro i
  have x := ((M.legal Γ).snoc Γ.wf.wf (M.typeName (relativeCode d)) i).action r
  rw [Ty.ps_id,Ty.sub_id] at x
  exact x

theorem discharge46 {z : Judgment sig Γ.n (Γ.m+1)}
    (j : Derivation Γ.base (Γ.tel.snoc (.relativeFunext φ ψ A a)) z) :
    At (@M.table) (M.with46 d) z :=
  (M.result j).2 (M.with46_legal d)

/-- Apply a proved implication with premise 4.6 to the semantic witness. -/
def apply46 (d : ExtensionData Γ.base Γ.tel φ ψ A a) (C : Code Γ)
    (w : Witness Γ.base Γ.tel ((Ty.relativeFunext φ ψ A a).arrow C.expr)) :
    (M.typeAt C).Value := by
  let F := M.typeAt (relativeCode d)
  let Z := (M.typeAt C).pull F.projection
  have p : Named (@M.table) (M.env Γ) ((Ty.relativeFunext φ ψ A a).arrow C.expr) (F.pi Z) :=
    .pi (M.typeName (relativeCode d)) ((M.typeName C).shift Γ.wf.wf F)
  let f := (Reads.atName ((M.result w.typed).2 (M.legal Γ)) Γ.wf.wf w.typed.regular.out p).choose
  exact (applyAt Z.name f).pull (graph (M.axiom46Section d))

end Model

end
end RSTT.Simplicial.Split.Open
