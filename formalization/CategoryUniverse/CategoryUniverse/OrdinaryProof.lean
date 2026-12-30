import CategoryUniverse.SmallCodes
import CategoryUniverse.Relative
import CategoryUniverse.Detect
import CategoryUniverse.Invariant
import Straightening.Naturality

/-! From a selected ordinary name to an internal equivalence in its
entire context, retaining the marked comparison on the row. -/
open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.CategoryUniverse
open Simplicial.Transfer Simplicial.Transfer.Double Simplicial.Transfer.Reedy
open Simplicial.Split Simplicial.Families Simplicial.DirectedUniverse.Modal.Resolved
open World World.Categories Simplicial.DirectedUniverse.Modal.OpenCodes.Geometry
open RSTT.RezkComparison RSTT.Simplicial.Split.Classified
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000
set_option maxRecDepth 5100
open Grothendieck Grothendieck.HornLifts Simplicial.UniverseExtension
open Simplicial.Families.Universe Simplicial.Split.Parameter
open Simplicial.Split.External HomotopicalAlgebra

namespace OrdinaryFamilies
theorem complete_total : IsCompleteSegalSpaceSpec (Reedy.obj Elements.total.{u}) :=
  of_iso (Reedy.present _) (category_family universal.cocartesian).1

variable {T : Double.{u+1}} (a : Hom T Codes.U.{u}) (d : Hom T codes.{u})

theorem complete_decode (h : IsCompleteSegalSpaceSpec (Reedy.obj T)) :
    IsCompleteSegalSpaceSpec (Reedy.obj (Elements.decode d).total) :=
  isCompleteSegalSpaceSpec_of_isPullback (Reedy.context Elements.project d)
    Elements.relative.reedy complete_total (Categories.complete catInfinity) h

abbrev domain := Codes.el a
abbrev target : TypeOver T := Elements.decode d

theorem isoInner (h : IsCompleteSegalSpaceSpec (Reedy.obj T))
    (t : IsCompleteSegalSpaceSpec (Reedy.obj (domain a).total)) :
    Relative (Reedy.map (domain a).projection) := by
  have r : IsReedyFibration (Reedy.map (domain a).projection) := pull_fibration _ _ (domain a).d.ok
  exact ⟨r,relativeHorizontalRestriction_innerHorn_rlp_monomorphisms r t.1 h.1,
    relativeHorizontalRestriction_coherentSource_rlp_monomorphisms r t h⟩

variable (m : Field (domain a) (target d))

abbrev application : Hom (domain a).total (target d).total :=
  Sec.extend (domain a).projection m

theorem internal_iff : Nonempty (equivalent (domain a) (target d) m).Value ↔
    Levelwise (application a d m) := by
  let A := domain a
  let C := target d
  let D : Display admissible.{u+1} :=
    ⟨_,_,sum A.d.p (paths C.d).q,sum_fib A.d.ok (paths_valid C.d).endpoints⟩
  exact Fibers.equiv_iff (p:=A.d.p) (q:=C.d.p) (a:=A.name) (b:=C.name)
    m A.d.ok (paths_valid C.d) (paths_valid D)

abbrev rowMap := rowZero.map (Reedy.map (application a d m))

theorem row_over : rowMap a d m ≫ Elements.drop d = projection a := rfl

def field (f : Hom (domain a).total (target d).total)
    (e : (target d).projection.comp f = (domain a).projection) :
    Field (domain a) (target d) :=
  ⟨(Elements.value d).comp f, ((Sec.var Elements.project d).pull f).lies.trans
    (congrArg d.comp e)⟩

theorem computes (f : Hom (domain a).total (target d).total)
    (e : (target d).projection.comp f = (domain a).projection) :
    application a d (field a d f e) = f := by
  apply Hom.ext
  intro i j x
  exact Subtype.ext (Prod.ext (Hom.at e x).symm rfl)

theorem extend (h : IsCompleteSegalSpaceSpec (Reedy.obj T))
    (t : IsReedyFibrant (Reedy.obj (domain a).total))
    (g : MapOver (projection a) (Elements.drop d)) :
    ∃ m : Field (domain a) (target d), rowMap a d m = g.hom := by
  have hd : IsReedyFibration (Reedy.map (target d).projection) := (Elements.coherent d).reedy
  obtain ⟨f,w,e⟩ := extendRowOver hd (complete_decode d h) h t g.hom
    (Reedy.map (domain a).projection) g.over
  have k : (target d).projection.comp (Native.read f) = (domain a).projection := by
    have k' : Reedy.map (Native.read f) ≫ Reedy.map (target d).projection =
        Reedy.map (domain a).projection := by rw [Native.read_map,e]
    apply Hom.ext
    intro i j x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app k'
      (op ⦋i⦌)) (op ⦋j⦌)) x
  refine ⟨field a d _ k,?_⟩
  rw [rowMap,computes,Native.read_map,w]

/-- Marked data include the horizontal map of this very field. -/
structure Interprets : Prop where
  internal : Nonempty (equivalent (domain a) (target d) m).Value
  categorical : SimplicialMap.IsCategoricalEquivalence (rowMap a d m)
  preserves : ∀ e, HigherToposTheory.IsCocartesianEdge (projection a) e →
    HigherToposTheory.IsCocartesianEdge (Elements.drop d) (e ≫ rowMap a d m)

theorem transfer (h : IsCompleteSegalSpaceSpec (Reedy.obj T))
    (t : IsCompleteSegalSpaceSpec (Reedy.obj (domain a).total))
    (c : Straightening.Comparison (projection a) (Elements.code d)) :
    ∃ m : Field (domain a) (target d), Interprets a d m := by
  let g := between c (Elements.classified d)
  have eq : SimplicialMap.IsCategoricalEquivalence g.hom := between_equivalence _ _
  obtain ⟨f,w⟩ := extend a d h t.1.1 g
  have hw : SimplicialMap.IsCategoricalEquivalence (rowMap a d f) := w.symm ▸ eq
  refine ⟨f,(internal_iff a d f).mpr (Detect.levelwise t (complete_decode d h) _ hw.categoricalEquivalences),hw,?_⟩
  rw [w]
  exact g.preserves

open Simplicial.DirectedUniverse.Inverse

theorem path {a b : Hom T Codes.U.{u}} (f : Maps.FunctionOn a b)
    (h : Levelwise (Maps.total f)) : Nonempty (Deformation a b) := by
  let y := Maps.pack f
  have hw : Levelwise (Maps.total (Maps.read y)) := by
    unfold y
    rw [Maps.read_pack]
    exact h
  obtain ⟨s⟩ := (Fibers.equiv_iff (Maps.read y) genericReedy
    VerticalUA.validQ VerticalUA.validR).mpr hw
  let v : Sec (Maps.witness VerticalUA.Q VerticalUA.R) y :=
    ⟨Sec.extend y ⟨s.map,s.lies.trans (Maps.predicate_pull _ y)⟩,rfl⟩
  let r := VerticalUA.e.map.comp b
  let src := Maps.source.comp (Maps.witness VerticalUA.Q.{u} VerticalUA.R)
  let tgt := Maps.target.comp (Maps.witness VerticalUA.Q.{u} VerticalUA.R)
  have e : tgt.comp v.map = tgt.comp r := by
    have q := congrArg (fun k => Maps.target.comp (Hom.comp k b)) VerticalUA.e.lies
    exact (congrArg Maps.target.comp v.lies).trans q.symm
  obtain ⟨l,_⟩ := Deformation.connect
    (Maps.second_trivial _ _ VerticalUA.validQ VerticalUA.validR) e
  have u : src.comp r = b :=
    congrArg (fun k => Maps.source.comp (Hom.comp k b)) VerticalUA.e.lies
  exact ⟨⟨src.comp l.run,(congrArg src.comp l.start).trans (congrArg Maps.source.comp v.lies),
    (congrArg src.comp l.finish).trans u⟩⟩

theorem classified_path {E B : Double.{u+1}} {p : Hom E B} (C : Classification p Codes.d)
    (k : Hom T B) (f : Sec p (k.comp (Sec.drop Codes.d a)))
    (w : Levelwise (Fibers.total (p:=Codes.d) (a:=a) (b:=k) f)) :
    Nonempty (Deformation a (C.name.comp k)) :=
  path (a:=a) (b:=C.name.comp k) (C.encode f)
    (VerticalUA.Classified.weak (p:=Codes.d) (a:=a) (b:=k) C f w)

theorem Interprets.code_path (w : Interprets a d m) :
    Nonempty (Deformation a (SmallCodes.forget.comp d)) :=
  classified_path a (p:=Elements.project) SmallCodes.coding d m ((internal_iff a d m).mp w.internal)

open TinyInterval.Derived
abbrev admitted (a : Hom T Codes.U.{u}) [SSet.InnerFibration (projection a)] :=
  trivialFibrations _ (Limits.pullback.snd (TinyInterval.Derived.Selection.project (projection a))
    (TinyInterval.Derived.Selection.base (𝟙 _)))

theorem isofib (h : IsCompleteSegalSpaceSpec (Reedy.obj T))
    (t : IsCompleteSegalSpaceSpec (Reedy.obj (domain a).total)) :
    SSet.quasicategoryIsofibrations (projection a) :=
  rowZero_quasicategoryIsofibrations_of_isReedyFibration (isoInner a h t).reedy t h

theorem inner (h : IsCompleteSegalSpaceSpec (Reedy.obj T))
    (t : IsCompleteSegalSpaceSpec (Reedy.obj (domain a).total)) :
    SSet.InnerFibration (projection a) :=
  ((SSet.quasicategoryIsofibrations_iff _).mp (isofib a h t)).1

variable (h : IsCompleteSegalSpaceSpec (Reedy.obj T))
    (t : IsCompleteSegalSpaceSpec (Reedy.obj (domain a).total))

/-- The actual field over T gives a categorical equivalence of zero rows. -/
theorem reads (e : Nonempty (equivalent (domain a) (target d) m).Value)
    (h : IsCompleteSegalSpaceSpec (Reedy.obj T))
    (t : IsCompleteSegalSpaceSpec (Reedy.obj (domain a).total)) :
    SSet.categoricalEquivalences (rowMap a d m) :=
  Detect.row t.1.1 (complete_decode d h).1.1 _ ((internal_iff a d m).mp e)

/-- The ordinary name returns up to a vertical path and the marked
comparison is the horizontal map of the internal equivalence itself. -/
theorem classify (pass : @admitted T a (inner a h t)) :
    ∃ (d : Hom T codes.{u}) (m : Field (domain a) (target d)), Interprets a d m ∧
        Nonempty (Deformation a (SmallCodes.forget.comp d)) := by
  have := inner a h t
  obtain ⟨d,⟨c⟩⟩ := (refines_tiny a h.1.1).mp pass
  obtain ⟨m,w⟩ := transfer a d h t c
  exact ⟨d,m,w,w.code_path⟩


include h t in
theorem reflects (e : Nonempty (equivalent (domain a) (target d) m).Value) :
    IsCocartesianFibration (projection a) ∧
      ∀ u, HigherToposTheory.IsCocartesianEdge (projection a) u ↔
        HigherToposTheory.IsCocartesianEdge (Elements.drop d) (u ≫ rowMap a d m) := by
  have : (Elements.base (T:=T)).Quasicategory := h.1.quasicategory_rowZero
  exact cocartesian_transfer
    (SSet.categoricalFibrations_of_quasicategoryIsofibrations (isofib a h t))
    (Elements.cocartesian d) _ (row_over a d m) (reads a d m e h t)

theorem classification :
    @admitted T a (inner a h t) ↔
      ∃ (d : Hom T codes.{u}) (m : Field (domain a) (target d)),
        Nonempty (equivalent (domain a) (target d) m).Value := by
  have := inner a h t
  constructor
  · intro p
    obtain ⟨d,m,w,_⟩ := classify a h t p
    exact ⟨d,m,w.internal⟩
  · rintro ⟨d,m,e⟩
    exact (tiny a).mp ((factor a).mpr (reflects a d m h t e).1)

end OrdinaryFamilies

namespace Diagrams
open Straightening
theorem marked_natural {X Y : SSet.{u}} (j : X ⟶ Y) :
    AreHomotopic (transfer Y ≫ markedPullback j)
      (change (Straightening.lift.map j) ≫ transfer X) :=
  ((marked_reindex j).comp_left (transfer Y)).trans (transfer_natural j)
end Diagrams
end
end RSTT.CategoryUniverse
