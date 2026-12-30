import AbstractSoundness.Realization
import Semantics.Sets

/-!
# A concrete realization from generalized elements

For a test context W, the realized context X consists of maps W → X.
The fiber of A at f is the set of typed terms of A[f] in W. Evaluating
at the identity detects equations. The construction applies to every
split CwF, including the structural reduct of system C.
-/

namespace RSTT.Classifying
open Semantics
universe o h t s
variable {N : CwF.{o,h,t,s}} {X Y W : N.Con}

/-- Universe of the target sets accommodates both substitutions and terms. -/
def probe (W : N.Con) : Realization N sets.{max h s} where
  obj X := ULift.{s} (N.Hom W X)
  map f u := ⟨N.comp f u.down⟩
  id X := funext fun x => congrArg ULift.up (N.id_comp x.down)
  comp f g := funext fun x => congrArg ULift.up (N.assoc f g x.down)
  pullback := by
    intro X Y A f B e
    constructor
    · funext x
      exact congrArg ULift.up ((N.assoc _ _ x.down).symm.trans
        ((congrArg (fun k => N.comp k x.down) (N.p_lift e)).trans (N.assoc _ _ _)))
    intro Z u v c
    have d := fun z : Z => N.lift_pullback e (u z).down (v z).down
      (congrArg ULift.down (congrFun c z))
    refine ⟨fun z => ⟨(d z).choose⟩, funext (fun z => congrArg ULift.up (d z).choose_spec.1),
      funext (fun z => congrArg ULift.up (d z).choose_spec.2.1), ?_⟩
    intro b l r
    funext z
    exact congrArg ULift.up ((d z).choose_spec.2.2 (b z).down
      (congrArg ULift.down (congrFun l z)) (congrArg ULift.down (congrFun r z)))

namespace probe

variable {A : N.Ty X}

/-- The generic typed element of the family at a generalized point. -/
def variableAt (A : N.Ty X) (z : N.Hom W (N.extend A)) :
    N.At (N.subTy A (N.comp (N.p A) z)) :=
  ⟨N.subTm (N.q A) z, by rw [N.tp_subTm, N.tp_q, N.subTy_comp]⟩

def pack (x : N.At A) : Element.{max h s} := ⟨ULift.{h} (N.At A), ULift.up x⟩

theorem pack_eq {B : N.Ty X} (x : N.At A) (y : N.At B) (e : A = B) :
    pack x = pack y ↔ x.val = y.val := by
  subst B
  constructor
  · intro k
    have t : ULift.up x = (ULift.up y : ULift.{h} (N.At A)) := eq_of_heq (Sigma.mk.inj k).2
    exact congrArg (fun v => v.down.val) t
  · intro k
    exact congrArg pack (Subtype.ext k)

private theorem tagged.{u} (a : Element.{u}) {B : Type u} (p : a.1 = B) :
    (⟨B, cast p a.2⟩ : Element) = a := by
  cases p
  rfl

def classify (W : N.Con) (A : N.Ty X) : (probe W).Classifier A where
  code f := ULift.{h} (N.At (N.subTy A f.down))
  generic z := ⟨_, ULift.up (variableAt A z.down)⟩
  typed := rfl
  represent := by
    intro Z u a e
    let x : ∀ z : Z, N.At (N.subTy A (u z).down) :=
      fun z => (cast (congrFun e z) (a z).2).down
    let b := fun z => N.pair A (u z).down (x z).val (x z).property
    have pb : ∀ z, N.comp (N.p A) (b z) = (u z).down := fun _ => N.p_pair ..
    have qb : ∀ z, N.subTm (N.q A) (b z) = (x z).val := fun _ => N.q_pair ..
    have read : ∀ z, (⟨_, ULift.up (variableAt A (b z))⟩ : Element.{max h s}) = a z := by
      intro z
      apply Eq.trans _ (tagged (a z) (congrFun e z))
      change (⟨ULift.{h} (N.At (N.subTy A (N.comp (N.p A) (b z)))),
        ULift.up (variableAt A (b z))⟩ : Element) =
        ⟨ULift.{h} (N.At (N.subTy A (u z).down)), ULift.up (x z)⟩
      exact (pack_eq (variableAt A (b z)) (x z) (congrArg (N.subTy A) (pb z))).mpr (qb z)
    refine ⟨fun z => ⟨b z⟩, funext (fun z => congrArg ULift.up (pb z)), funext read, ?_⟩
    intro j l r
    funext z
    have h : N.comp (N.p A) (j z).down = N.comp (N.p A) (b z) :=
      (congrArg ULift.down (congrFun l z)).trans (pb z).symm
    have k := (congrFun r z).trans (read z).symm
    change (⟨ULift.{h} (N.At (N.subTy A (N.comp (N.p A) (j z).down))),
      ULift.up (variableAt A (j z).down)⟩ : Element) =
      ⟨ULift.{h} (N.At (N.subTy A (N.comp (N.p A) (b z)))), ULift.up (variableAt A (b z))⟩ at k
    apply congrArg ULift.up
    apply N.hom_ext A h
    exact (pack_eq (variableAt A (j z).down) (variableAt A (b z))
      (congrArg (N.subTy A) h)).mp k

theorem interpret (a : N.At A) (f : N.Hom W X) :
    ((classify W A).interpret a).val ⟨f⟩ =
      (⟨ULift.{h} (N.At (N.subTy A f)), ULift.up (N.reindex a f)⟩ : Element) := by
  change (⟨ULift.{h} (N.At (N.subTy A (N.comp (N.p A) (N.comp (N.graph a).val f)))),
    ULift.up (variableAt A (N.comp (N.graph a).val f))⟩ : Element) = _
  apply (pack_eq (variableAt A (N.comp (N.graph a).val f)) (N.reindex a f)
    (by rw [← N.assoc, (N.graph a).property, N.id_comp])).mpr
  simp only [variableAt, ← N.subTm_comp, CwF.graph, N.q_pair, CwF.reindex]

theorem detects (a b : N.At A) :
    (classify X A).interpret a = (classify X A).interpret b ↔ a = b := by
  rw [Realization.Classifier.interpret_eq_iff]
  constructor
  · intro e
    have h : N.comp (N.graph a).val (N.id X) = N.comp (N.graph b).val (N.id X) :=
      congrArg ULift.down (congrFun e ⟨N.id X⟩)
    rw [N.comp_id, N.comp_id] at h
    exact (N.read_graph a).symm.trans
      ((congrArg N.read (Subtype.ext h)).trans (N.read_graph b))
  · rintro rfl
    rfl

end probe
end RSTT.Classifying
