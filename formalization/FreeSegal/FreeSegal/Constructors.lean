import FreeSegal.Diagrams
import OpenReedy.Reader

/-!
# The five local equations at any assigned signature

The coordinate reader builds a snoc context as the actual total space.
The generic map from the abstract comprehension property is therefore
the identity. All family comparisons below are made before forgetting
the constructor tags. Agreement of sections uses determinacy in one
family, with no uniqueness requirement on sections of that family.
-/
namespace RSTT.Simplicial.Split.FreeSegal
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter
open Parameter.OpenCore
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
open Descent Classifying
open Coordinates (family sectionAt)

variable {L : Profile} (M : Open.Model.{u} L) (K : M.coords.Basic)
  {n m : Nat} {B : Base (language L) n} {Γ : Ctx sig n m}
  {a : Ty sig n m} {x : Tm sig n m} {I : Cube sig} {J F : Shape I}

theorem generic {Δ : Context (language L)} (A : Code Δ) :
    Canonical.generic K A = (.id (M.typeAt A).total) := by
  apply Family.unique (M.typeAt A).forget
  · exact Canonical.proj K A
  · have q := Canonical.last K A
    change Element.pull (M.termAt A.last).forget _ = _ at q
    erw [M.newest] at q
    exact q

theorem binder {Δ : Context (language L)} (A : Code Δ) (C : Code A.snoc) :
    Canonical.bodyType K A (M.typeAt C).forget = (M.typeAt C).forget := by
  unfold Canonical.bodyType
  erw [generic M K]
  rfl

theorem observation (w : WFContext B Γ) (d : IsType B Γ a) (s : HasType B Γ x a) :
    Eval (@M.table) (M.env (Coordinates.fiber w)) x
      ((M.typeAt (family w d)).elem (Canonical.observation K w d s)) := by
  let v := sectionAt w s
  let T := M.typeAt (family w d)
  have p : (M.termAt v).type = T :=
    (M.valueType v).trans (M.tyRaw (C := family w d) rfl)
  have q : (M.termAt v).asValue p = Canonical.observation K w d s := by
    apply Sec.ext
    have h : (T.elem ((M.termAt v).asValue p)).forget = (M.termAt v).forget :=
      congrArg Tagged.Elem.forget ((M.termAt v).recover p)
    exact eq_of_heq (Element.mk.inj (h.trans (Canonical.observes K w d s).symm)).2
  rw [← q]
  have r : T.elem ((M.termAt v).asValue p) = M.termAt v := (M.termAt v).recover p
  exact r.symm ▸ M.valueRead v

theorem readDiagram (w : WFContext B Γ) (d : IsType B Γ a) (F : Shape I)
    (f : IsType B Γ (.diagram F a)) :
    M.typeAt (family w f) = diagram (M.typeAt (family w d)) F :=
  (M.typeName (family w f)).agree (nameDiagram w.wf (M.typeName (family w d)) F) w.wf f

theorem readRestriction (w : WFContext B Γ) (d : IsType B Γ a)
    (i : Shape.Inclusion theory J F) (f : IsType B Γ (.diagram F a)) :
    let A := (M.typeAt (family w d)).forget
    let V := family w f
    ∃ s : Hom (M.space V.snoc) (Double.power (horiz (shape F)) A.d.E),
      (M.termAt V.last).forget = (⟨(diagrams A F).d,s⟩ : Element admissible _) ∧
      (M.termAt (sectionAt (.snoc w f) (body i d))).forget =
        (⟨(diagrams A J).d,Canonical.openMap i s⟩ : Element admissible _) := by
  let V := family w f
  let A := M.typeAt (family w d)
  let g := (M.typeAt V).projection
  have hv : (M.termAt V.last).type = diagram (A.pull g) F := by
    erw [M.newest, diagramPull, ← readDiagram M w d F f]
    exact Tagged.Ty.newest_type _
  let s := (M.termAt V.last).asValue hv
  have hs : (diagram (A.pull g) F).elem s = M.termAt V.last := (M.termAt V.last).recover hv
  have v : Eval (@M.table) (M.env V.snoc) V.last.expr ((diagram (A.pull g) F).elem s) := by
    rw [hs]
    exact M.valueRead V.last
  refine ⟨s.map,congrArg Tagged.Elem.forget hs.symm,?_⟩
  let y := sectionAt (.snoc w f) (body i d)
  have k : (M.termAt y).type = diagram (A.pull g) J := by
    have p := (nameDiagram w.wf (M.typeName (family w d)) J).shift w.wf (M.typeAt V)
    exact ((M.valueExists y).choose_spec.1.agree p w.wf y.ok.regular.out).trans
      (diagramPull A J g).symm
  obtain ⟨r,u,q⟩ := restriction w.wf i s v
  have z := (M.valueRead y).agree u w.wf
    (k.trans ((diagram (A.pull g) J).elem_type r).symm) y.ok
  exact (congrArg Tagged.Elem.forget z).trans (congrArg (Element.mk _) q)

theorem constructors : Constructors B K where
  pi := by
    intro m Δ w a b d c
    erw [binder M K (family w d) (family (.snoc w d) c)]
    exact congrArg Tagged.Ty.forget ((M.typeName (family w (.piF d c))).agree
      (.pi (M.typeName (family w d)) (M.typeName (family (.snoc w d) c))) w.wf (.piF d c))
  sigma := by
    intro m Δ w a b d c
    erw [binder M K (family w d) (family (.snoc w d) c)]
    exact congrArg Tagged.Ty.forget ((M.typeName (family w (.sigmaF d c))).agree
      (.sigma (M.typeName (family w d)) (M.typeName (family (.snoc w d) c))) w.wf (.sigmaF d c))
  path := by
    intro m Δ w a x y d s t
    exact congrArg Tagged.Ty.forget ((M.typeName (family w (.pathF d s t))).agree
      (.path (M.typeName (family w d)) (observation M K w d s) (observation M K w d t))
      w.wf (.pathF d s t))
  diagram := by
    intro m Δ w a d I F
    exact congrArg Tagged.Ty.forget (readDiagram M w d F (Diagram.form F d))
  abstractOpen := by
    intro m Δ w a d I J F i f
    exact readRestriction M w d i f

end
end RSTT.Simplicial.Split.FreeSegal
