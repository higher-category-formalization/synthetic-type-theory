import DirectedTriangle.Square

/-! The triangular sweep from the initial vertex to the opposite edge. -/
open CategoryTheory
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Triangle
open Transfer Transfer.Double Families Families.Universe
open Transfer.Reedy hiding decode
open Split hiding proj
open UniverseExtension Families.Covariant Transfer.Geometric Inverse
universe u v w r
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096


abbrev W (s : Bool) := Double.power (region s) Spaces.{u}
abbrev H := W.{u} true
abbrev leg1 : Hom H.{u} Action.arrows := restrict (bot true) Spaces
abbrev leg2 : Hom H.{u} Action.arrows := restrict (side true) Spaces
abbrev a := Action.start.comp leg1.{u}
abbrev b := Action.finish.comp leg1.{u}
abbrev c := Action.finish.comp leg2.{u}
abbrev f : Hom (total a.{u}) (total b) := read (Action.comparison.comp leg1)
abbrev g : Hom (total b.{u}) (total c) := read (Action.comparison.comp leg2)

def assembly := grid f.{u} g rfl rfl
def filler : Hom H.{u} (W false) := curry (shaped f g rfl rfl false)
abbrev forget : Hom (W.{u} false) H := restrict inc Spaces

def spine (s : Bool) : Hom Spine (region s) where
  app z := ⟨z.t,z.u,z.le,fun _ => z.spine rfl⟩
  nat _ _ _ := rfl

abbrev paramH (s : Bool) : Hom (W.{u} s) H := restrict (spine s) Spaces
abbrev T (s : Bool) := uncurry (.id (W.{u} s))
abbrev E (s : Bool) := total (T.{u} s)
abbrev ps (s : Bool) := (fst _ _).comp (proj (T.{u} s))
abbrev pt (s : Bool) := (snd _ _).comp (proj (T.{u} s))
abbrev firstLeg (s : Bool) := leg1.comp (paramH.{u} s)
abbrev secondLeg (s : Bool) := leg2.comp (paramH.{u} s)

abbrev A (s : Bool) := total (a.comp (paramH.{u} s))
abbrev onSide (s : Bool) := (T.{u} s).comp (base (W s) (side s))
abbrev Y (s : Bool) := total (onSide.{u} s)

variable (s : Bool)

def enter0 : Hom (A.{u} s) (E s) :=
  ⟨fun z => ⟨((z.val.1,origin s),z.val.2),z.property⟩,fun _ _ _ => rfl⟩

def enterSide : Hom (Y.{u} s) (E s) :=
  ⟨fun z => ⟨((z.val.1.1,(side s).app z.val.1.2),z.val.2),z.property⟩,
    fun _ _ _ => rfl⟩

theorem mono : Mono (map (glue (enter0.{u} s) (enterSide s))) := by
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro m
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro n
  apply (mono_iff_injective _).mpr
  rintro (x|x) (y|y) e
  · exact congrArg Sum.inl (Subtype.ext (Prod.ext
      (congrArg (fun z : (E.{u} s).level _ _ => z.val.1.1) e) (congrArg (elt (T s)).app e)))
  · exact False.elim ((by decide : (0 : Fin 2) ≠ 1)
      (congrArg (fun z : (E.{u} s).level m.unop.len n.unop.len =>
        (show Position s _ from z.val.1.2).t 0) e))
  · exact False.elim ((by decide : (1 : Fin 2) ≠ 0)
      (congrArg (fun z : (E.{u} s).level m.unop.len n.unop.len =>
        (show Position s _ from z.val.1.2).t 0) e))
  · exact congrArg Sum.inr (Subtype.ext (Prod.ext (Prod.ext
      (congrArg (fun z : (E.{u} s).level _ _ => z.val.1.1) e)
      (congrArg (fun z : (E.{u} s).level _ _ => z.val.1.2.u) e)) (congrArg (elt (T s)).app e)))

def shift : Hom (prod (E.{u} s) intervalObject) (prod (W s) (region s)) where
  app z := (z.1.val.1.1,advance z.1.val.1.2 z.2)
  nat _ _ _ := rfl

def route := curry ((T s).comp (shift.{u} s))

def landing : Hom (E.{u} s) (prod (W s) intervalObject) :=
  ⟨fun z => (z.val.1.1,z.val.1.2.u),fun _ _ _ => rfl⟩

theorem shift_zero : (shift s).comp (pinAt (E.{u} s) 0) = proj (T s) :=
  Hom.ext fun z => Prod.ext rfl (advance_zero z.val.1.2)

theorem shift_one : (shift s).comp (pinAt (E.{u} s) 1) =
    (base (W s) (side s)).comp (landing s) :=
  Hom.ext fun z => Prod.ext rfl (advance_one z.val.1.2)

theorem route_zero : Action.start.comp (route.{u} s) = (T s).comp (proj (T s)) :=
  (at_curry _ _).trans (congrArg (T s).comp (shift_zero s))

theorem route_one : Action.finish.comp (route.{u} s) = (onSide s).comp (landing s) :=
  (at_curry _ _).trans (congrArg (T s).comp (shift_one s))

def args : Hom (E.{u} s) Action.initialData :=
  Sec.extend (route s) ⟨(decode (T s)).tag,(route_zero s).symm⟩

theorem starts : (args.{u} s).comp (enter0 s) = input (firstLeg s) := by
  have k : (shift s).comp (Families.over (enter0.{u} s) intervalObject) =
      (base (W s) (bot s)).comp (Families.over (proj (a.comp (paramH s))) intervalObject) :=
    Hom.ext fun z => Prod.ext rfl (advance_first z.2)
  have h : (route s).comp (enter0.{u} s) = (firstLeg s).comp (proj (a.comp (paramH s))) :=
    (curry_pre _ _).symm.trans ((congrArg curry (congrArg (T s).comp k)).trans
      ((curry_pre _ (uncurry (firstLeg s))).trans (congrArg (fun d => Hom.comp d (proj _)) (curry_uncurry _))))
  exact Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at h z) rfl)

def constLift := curry ((decode (onSide.{u} s)).tag.comp (fst _ intervalObject))

theorem ends : Action.arrowsToInputs.comp (constLift.{u} s) = (args s).comp (enterSide s) := by
  have k : (shift s).comp (Families.over (enterSide.{u} s) intervalObject) =
      (base (W s) (side s)).comp ((proj (onSide s)).comp (fst _ _)) :=
    Hom.ext fun z => Prod.ext rfl (advance_side z.1.val.1.2 z.2)
  have h : (route s).comp (enterSide.{u} s) = (postAt _ pointed).comp (constLift s) :=
    (curry_pre _ _).symm.trans (congrArg curry (congrArg (T s).comp k))
  exact Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at h.symm z) (Hom.at (at_curry _ 0) z))

theorem solution :
    ∃ l : Hom (E.{u} s) (Double.power intervalObject (Sec.context generic tests.inclusion)),
      Action.arrowsToInputs.comp l = args s ∧
      l.comp (enter0 s) = Action.chosen.comp (input (firstLeg s)) ∧
      l.comp (enterSide s) = constLift s :=
  fill_pair (mono s) Action.trivial (args s) _ _
    ((congrArg (fun z => Hom.comp z (Inverse.input (firstLeg s))) Action.chosen_lies).trans (starts s).symm) (ends s)

def carry := (atEnd _ 1).comp (Classical.choose (solution.{u} s))

theorem carry_over : pointed.comp (carry.{u} s) = (onSide s).comp (landing s) :=
  (congrArg (fun d => Action.finish.comp ((Sec.drop _ _).comp d))
    (Classical.choose_spec (solution s)).1).trans (route_one s)

theorem carry_zero : raw.comp ((carry.{u} s).comp (enter0 s)) =
    (elt (Action.finish.comp (firstLeg s))).comp (read (Action.comparison.comp (firstLeg s))) :=
  (congrArg (fun d => raw.comp ((atEnd _ 1).comp d))
    (Classical.choose_spec (solution s)).2.1).trans (computes (firstLeg s)).symm

theorem carry_one : (carry.{u} s).comp (enterSide s) = (decode (onSide s)).tag :=
  (congrArg (atEnd _ 1).comp (Classical.choose_spec (solution s)).2.2).trans (at_curry _ 1)

end
end RSTT.Simplicial.DirectedUniverse.Triangle
