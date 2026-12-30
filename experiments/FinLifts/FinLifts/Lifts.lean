import FinLifts.Nerve
import FinLifts.Basic
import HigherToposTheory.Chapter3.MarkedSimplicialSets

/-!
# Lifts over inert maps and the extra lifts over all maps
-/

namespace RSTT.FinLifts
open CategoryTheory HigherToposTheory HigherToposTheory.NerveSimplices
open ClassifyingDiagram ClassifyingDiagram.FinGeometry Simplicial.Transfer.FinStar
open scoped _root_.Simplicial
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {q : Prop} {A : Type} [AddCommGroup A]
variable {X Y Z : ListObj q A}

abbrev p (q : Prop) (A : Type) [AddCommGroup A] := nerveMap (forget q A)

theorem inner (q : Prop) (A : Type) [AddCommGroup A] :
    SSet.InnerFibration (p q A) := innerFibration_nerveMap _

/-- Lift a general factorization problem. The decoration of the solution is
forced by cancellation in the output group. -/
theorem universal {u : X ⟶ Y} (h : push u.base X.color = Y.color) :
    Universal (forget q A) u := by
  intro Z g w e
  change Based Y.arity Z.arity at g
  change u.base.seq g = w.base at e
  have ha := w.allowed
  have hb := w.bound
  rw [← e] at ha hb
  rw [push_seq,h] at hb
  refine ⟨(⟨g,w.label - push g u.label,u.allowed.tail ha,hb⟩ : Op Y Z),
    ⟨rfl, Op.ext e ?_⟩, ?_⟩
  · change push g u.label + (w.label - push g u.label) = w.label
    exact add_sub_cancel _ _
  · rintro v ⟨hv,hvw⟩
    change v.base = g at hv
    have hl : push v.base u.label + v.label = w.label := congrArg Op.label hvw
    apply Op.ext hv
    change v.label = w.label - push g u.label
    rw [← hl,hv,add_sub_cancel_left]

/-- Lift universality forces equality in the color bound by comparison with
the canonical lift. -/
theorem necessary {u : X ⟶ Y} (h : Universal (forget q A) u) :
    push u.base X.color = Y.color := by
  obtain ⟨v,⟨hv,_⟩,_⟩ :=
    h (direct X u.base) (𝟙 _) (lift X u.allowed) (Based.right u.base)
  have a := v.bound
  change v.base = Based.id Y.arity at hv
  rw [hv,push_id] at a
  exact le_antisymm u.bound a

/-- An exact characterization in HCFP's cocartesian-edge predicate. -/
theorem cocart (u : X ⟶ Y) :
    IsCocartesianEdge (p q A) (edge u) ↔ push u.base X.color = Y.color :=
  (cocartesian_iff _ _).trans ⟨necessary,universal⟩

theorem lifts {m : ℕ} (X : ListObj q A) {f : Based X.arity m} (h : Allowed q f) :
    IsCocartesianEdge (p q A) (edge (lift X h)) := (cocart _).2 rfl

theorem projection_lifts (Y : ListObj q A) (j : Fin Y.arity) :
    IsCocartesianEdge (p q A) (edge (proj Y j)) := lifts Y (.inr (projection_inert j))

theorem constant_edge {C : Type} [SmallCategory C] (X : C) :
    (SSet.const (nerveEquiv.symm X) : Δ[1] ⟶ nerve C) = edge (𝟙 X) := by
  apply SSet.yonedaEquiv.injective
  exact (nerve.σ₀_mk₀_eq X).trans
    ((SSet.yonedaEquiv (X := nerve C) (n := ⦋1⦌)).apply_symm_apply (ComposableArrows.mk₁ (𝟙 X))).symm

def InertEdge (e : Δ[1] ⟶ nerve Pointed.Size) := Inert (SSet.yonedaEquiv e).hom

theorem inert_edge {x y : Pointed.Size} (f : x ⟶ y) :
    InertEdge (edge f) ↔ Inert f := by
  change Inert ((SSet.yonedaEquiv (X := nerve Pointed.Size) (n := ⦋1⦌))
    (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f))).hom ↔ _
  rw [Equiv.apply_symm_apply]
  rfl

def base : MarkedSSet.{0} where
  obj := nerve Pointed.Size
  marked := {e | InertEdge e}
  const_mem := by
    intro x
    obtain ⟨X,rfl⟩ := nerveEquiv.symm.surjective x
    rw [constant_edge]
    exact (inert_edge _).2 (inert_id _)

/-- The markings are the cocartesian edges over inert maps. -/
def total (q : Prop) (A : Type) [AddCommGroup A] : MarkedSSet.{0} where
  obj := nerve (ListObj q A)
  marked := {e | InertEdge (e ≫ p q A) ∧ IsCocartesianEdge (p q A) e}
  const_mem := by
    intro x
    obtain ⟨X,rfl⟩ := nerveEquiv.symm.surjective x
    rw [constant_edge]
    refine ⟨?_, (cocart _).2 (push_id _)⟩
    rw [p,edge_map]
    exact (inert_edge _).2 (inert_id _)

def marked (q : Prop) (A : Type) [AddCommGroup A] : total q A ⟶ base :=
  ⟨p q A, fun h => h.1⟩

theorem marked_iff (u : X ⟶ Y) :
    edge u ∈ (total q A).marked ↔ Inert u.base ∧ push u.base X.color = Y.color := by
  change InertEdge (edge u ≫ nerveMap (forget q A)) ∧ IsCocartesianEdge (p q A) (edge u) ↔ _
  rw [edge_map, inert_edge, cocart]
  rfl

theorem inert_lift (q : Prop) (A : Type) [AddCommGroup A]
    (x : Δ[0] ⟶ nerve (ListObj q A)) (e : Δ[1] ⟶ nerve Pointed.Size)
    (he : e ∈ base.marked) (hx : x ≫ p q A = SSet.stdSimplex.δ 1 ≫ e) :
    ∃ u : Δ[1] ⟶ nerve (ListObj q A),
      SSet.stdSimplex.δ 1 ≫ u = x ∧ u ≫ p q A = e ∧ u ∈ (total q A).marked := by
  obtain ⟨X, rfl⟩ := point_surjective x
  obtain ⟨a,b,f,rfl⟩ := edge_exists e
  obtain rfl : (forget q A).obj X = a :=
    point_injective ((point_map _ _).symm.trans (hx.trans (edge_source _)))
  have h := (inert_edge _).1 he
  let u := lift X (f := f) (.inr h)
  exact ⟨edge u, edge_source u, edge_map _ u, (marked_iff _).2 ⟨h,rfl⟩⟩

theorem everywhere (A : Type) [AddCommGroup A] :
    IsCocartesianFibration (p True A) := by
  rw [isCocartesianFibration_iff_shared]
  refine ⟨(SSet.innerFibration_iff _).1 (inner _ _), fun x e hx => ?_⟩
  obtain ⟨X,rfl⟩ := point_surjective x
  obtain ⟨a,b,f,rfl⟩ := edge_exists e
  obtain rfl : (forget True A).obj X = a :=
    point_injective ((point_map _ _).symm.trans (hx.trans (edge_source _)))
  let u := lift X (f := f) (.inl trivial)
  exact ⟨edge u, edge_source u, edge_map _ u,
    (isCocartesianEdge_iff_shared _ _).1 (lifts _ _)⟩

theorem fold_not_inert : ¬ Inert fold := by
  intro h
  exact (by decide : (1 : Fin 3) ≠ 2)
    ((h 1 (by decide)).unique (by rfl : fold.act 1 = 1) (by rfl : fold.act 2 = 1))

theorem restricted (A : Type) [AddCommGroup A] :
    ¬ IsCocartesianFibration (p False A) := by
  intro h
  let X : ListObj False A := ⟨2,0⟩
  let f : (⟨2⟩ : Pointed.Size) ⟶ ⟨1⟩ := fold
  obtain ⟨e,_,hproject,_⟩ := ((isCocartesianFibration_iff_shared _).1 h).2
    (point X) (edge f) ((point_map _ _).trans (edge_source _).symm)
  obtain ⟨Y,Z,u,rfl⟩ := edge_exists e
  have i : InertEdge (edge f) := by
    rw [← hproject,p,edge_map,inert_edge]
    exact u.allowed.resolve_left id
  exact fold_not_inert ((inert_edge f).1 i)

/-- The color bound can be strict even over the identity. -/
def rise (q : Prop) (A : Type) [AddCommGroup A] :
    (⟨1,0⟩ : ListObj q A) ⟶ ⟨1,fun _ => 1⟩ :=
  (⟨.id _,0,.inr (inert_id _),by rw [push_id]; exact fun _ => zero_le_one⟩ :
    Op (⟨1,0⟩ : ListObj q A) ⟨1,fun _ => 1⟩)

theorem noninvertible (q : Prop) (A : Type) [AddCommGroup A] :
    ¬ IsIso (rise q A) := by
  intro h
  have e : (inv (rise q A)).base = .id 1 :=
    (Based.left _).symm.trans (congrArg Op.base (IsIso.hom_inv_id (rise q A)))
  have b := (inv (rise q A)).bound
  rw [e] at b
  change push (.id 1) (fun _ => (1 : ℤ)) ≤ (0 : Colors 1) at b
  rw [push_id] at b
  exact (by decide : ¬ (1 : ℤ) ≤ 0) (b 0)

/-- The noninvertible vertical edge fails the stronger edge condition of
a left fibration. This holds even in the all-arrows case. -/
theorem not_left (q : Prop) (A : Type) [AddCommGroup A] :
    ¬ LeanFormalizations.Quasicategories.leftFibrations (p q A) := by
  intro h
  have e := LeanFormalizations.Quasicategories.isCocartesianEdge_of_leftFibrations
    _ h (edge (rise q A))
  have b := (cocart _).1 ((isCocartesianEdge_iff_shared _ _).2 e)
  change push (.id 1) (0 : Colors 1) = (fun _ => (1 : ℤ)) at b
  rw [push_id] at b
  exact (by decide : (0 : ℤ) ≠ 1) (congrFun b 0)

/-- Color reconstruction by the standard projections. -/
def gather (q : Prop) (A : Type) {n : ℕ} (xs : Fin n → Colors 1) :
    ListObj q A := ⟨n,fun j => xs j 0⟩

theorem at_gather (q : Prop) (A : Type) {n : ℕ} (xs : Fin n → Colors 1) (j : Fin n) :
    atOne (gather q A xs) j = ⟨1,xs j⟩ := by
  change ListObj.mk 1 (push (FinGeometry.projection j) _) = _
  congr 1
  funext i
  have h : i = 0 := by omega
  subst i
  exact projection_action _ _

theorem assemble_projection (q : Prop) (A : Type) [AddCommGroup A] {n : ℕ}
    (xs : Fin n → Colors 1) (j : Fin n) :
    ∃ u : gather q A xs ⟶ ⟨1,xs j⟩,
      u.base = FinGeometry.projection j ∧ edge u ∈ (total q A).marked := by
  have h : push (FinGeometry.projection j) (gather q A xs).color = xs j := by
    funext i
    have hi : i = 0 := by omega
    subst i
    exact projection_action _ _
  exact ⟨(⟨_,0,.inr (projection_inert j),h.le⟩ : Op _ _),rfl,(marked_iff _).2
    ⟨projection_inert j,h⟩⟩

end
end RSTT.FinLifts
