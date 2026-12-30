import TaggedFamilies.Basic

/-!
# Comprehension with tagged syntax and underlying Reedy sections

The category of contexts is unchanged. A family over X extends X by
the original chosen pullback and a section acts by the original pairing.
-/
namespace RSTT.Simplicial.Split.Tagged
open Transfer Transfer.Double Families Semantics
universe u
noncomputable section

def cwf : CwF where
  Con := Double.{u}
  Hom := Hom
  id := .id
  comp := Hom.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  empty := terminal
  drop := Split.forget
  drop_unique := Split.model.drop_unique
  Ty := Ty
  Tm := Elem
  tp := Elem.type
  subTy := Ty.pull
  subTm := Elem.pull
  subTy_id _ := rfl
  subTm_id _ := rfl
  subTy_comp _ _ _ := rfl
  subTm_comp _ _ _ := rfl
  tp_subTm _ _ := rfl
  extend := Ty.total
  p := Ty.projection
  q := Ty.newest
  tp_q := Ty.newest_type
  pair _ f a h := Sec.extend f (a.asValue h)
  p_pair _ _ _ _ := rfl
  q_pair _ _ a h := a.recover h
  hom_ext := Ty.unique

variable {X W : Double.{u}} {T : Ty X}

def readValue (s : T.Value) : cwf.At T := ⟨T.elem s,T.elem_type s⟩
def value (a : cwf.At T) : T.Value := Elem.asValue a.val a.property

theorem read_value (a : cwf.At T) : readValue (value a) = a :=
  Subtype.ext (Elem.recover a.val a.property)

theorem value_read (s : T.Value) : value (readValue s) = s :=
  Ty.elem_inj (congrArg Subtype.val (read_value (readValue s)))

theorem read_pull (s : T.Value) (g : Hom W X) :
    readValue (T := T.pull g) (s.pull g) = cwf.reindex (readValue s) g := rfl

def forgetValue (a : cwf.At T) : Split.model.At T.forget :=
  ⟨Elem.forget a.val,congrArg Ty.forget a.property⟩

theorem forget_read (s : T.Value) :
    forgetValue (readValue s) = Split.readValue (A := T.forget) s := rfl

theorem forget_pair (g : Hom W X) (a : Elem W) (h : a.type = T.pull g) :
    cwf.pair T g a h = Split.model.pair T.forget g a.forget (congrArg Ty.forget h) := by
  have k : (a.asValue h).map =
      (a.forget.asValue (A := (T.pull g).forget) (congrArg Ty.forget h)).map := by
    have v : ∀ (A : Ty W) (e : a.type = A), (a.asValue e).map =
        (a.forget.asValue (A := A.forget) (congrArg Ty.forget e)).map := by
      intro A e
      subst A
      rfl
    exact v _ h
  exact Hom.ext fun z => Subtype.ext (Prod.ext rfl (Hom.at k z))

end
end RSTT.Simplicial.Split.Tagged
