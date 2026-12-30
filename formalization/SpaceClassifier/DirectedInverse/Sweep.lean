import DirectedInverse.Functions

/-!
# Moving a point forward along the remainder of its arrow

For an element over (a,t), lift the line s ↦ a(max(t,s)). At t=0
prescribe precisely the lift used by the comparison. At t=1 prescribe
the constant lift. Triviality of A.29 gives a single simultaneous
choice, including all mixed simplices.
-/
open CategoryTheory
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Inverse
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Families.Covariant Transfer.Geometric
universe u v w r
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000


section Union

variable {X Y Z E B : Double.{u}}

def union (X Y : Double.{u}) : Double.{u} where
  level m n := X.level m n ⊕ Y.level m n
  pull i j := Sum.map (X.pull i j) (Y.pull i j)
  id := by rintro _ _ (x|y) <;> simp [X.id,Y.id]
  comp := by rintro _ _ _ _ _ _ i j a b (x|y) <;> simp [X.comp,Y.comp]

def glue (a : Hom X Z) (b : Hom Y Z) : Hom (union X Y) Z where
  app := Sum.elim a.app b.app
  nat i j := by rintro (x|y); exact a.nat i j x; exact b.nat i j y

theorem fill_pair {i : Hom X Z} {j : Hom Y Z} (m : Mono (map (glue i j)))
    {p : Hom E B} (hp : Triv p) (g : Hom Z B) (a : Hom X E) (b : Hom Y E)
    (e : p.comp a = g.comp i) (h : p.comp b = g.comp j) :
    ∃ l : Hom Z E, p.comp l = g ∧ l.comp i = a ∧ l.comp j = b := by
  rw [Triv,isReedyTrivialFibration_iff_rlp_monomorphisms] at hp
  have eq : p.comp (glue a b) = g.comp (glue i j) := by
    apply Hom.ext
    rintro k l (x|y)
    · exact Hom.at e x
    · exact Hom.at h y
  obtain ⟨l,t,s⟩ := (lifting _ _).mpr (hp _ m) _ _ eq
  exact ⟨l,s,Hom.ext fun x => Hom.at t (.inl x),Hom.ext fun y => Hom.at t (.inr y)⟩

end Union

namespace Sweep

abbrev eval := uncurry (Hom.id Action.arrows.{u})

abbrev E := total eval.{u}
abbrev A := total Action.start.{u}
abbrev B := total Action.finish.{u}

def beginAt : Hom A.{u} E :=
  ⟨fun z => ⟨((z.val.1,constAt 0),z.val.2),z.property⟩,fun _ _ _ => rfl⟩

def endAt : Hom B.{u} E :=
  ⟨fun z => ⟨((z.val.1,constAt 1),z.val.2),z.property⟩,fun _ _ _ => rfl⟩

theorem mono : Mono (map (glue beginAt.{u} endAt)) := by
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro m
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro n
  apply (mono_iff_injective _).mpr
  rintro (x|x) (y|y) e
  · exact congrArg Sum.inl (Subtype.ext (Prod.ext
      (congrArg (fun z : E.{u}.level _ _ => z.val.1.1) e) (congrArg (elt eval).app e)))
  · exact False.elim ((by decide : (0 : Fin 2) ≠ 1)
      (congrArg (fun z : E.{u}.level m.unop.len n.unop.len =>
        (show Transfer.Arrow _ 1 from z.val.1.2) 0) e))
  · exact False.elim ((by decide : (1 : Fin 2) ≠ 0)
      (congrArg (fun z : E.{u}.level m.unop.len n.unop.len =>
        (show Transfer.Arrow _ 1 from z.val.1.2) 0) e))
  · exact congrArg Sum.inr (Subtype.ext (Prod.ext
      (congrArg (fun z : E.{u}.level _ _ => z.val.1.1) e) (congrArg (elt eval).app e)))

def later {m : ℕ} (a b : Transfer.Arrow m 1) : Transfer.Arrow m 1 :=
  ⟨fun i => max (a i) (b i),fun h => max_le_max (a.mono h) (b.mono h)⟩

def shift : Hom (prod E.{u} intervalObject) (prod Action.arrows intervalObject) where
  app z := (z.1.val.1.1,later z.1.val.1.2 z.2)
  nat _ _ _ := rfl

def route := curry (eval.comp shift.{u})

abbrev baseArrow := (fst _ _).comp (proj eval.{u})
abbrev tick := (snd _ _).comp (proj eval.{u})

theorem shift_zero : shift.comp (pinAt E.{u} 0) = proj eval := by
  apply Hom.ext
  intro m n z
  exact Prod.ext rfl (Transfer.Arrow.ext fun i => max_eq_left (Fin.zero_le _))

theorem shift_one : shift.comp (pinAt E.{u} 1) = (pinAt _ 1).comp baseArrow := by
  apply Hom.ext
  intro m n z
  exact Prod.ext rfl (Transfer.Arrow.ext fun i => max_eq_right (Fin.le_last _))

theorem route_zero : Action.start.comp route.{u} = eval.comp (proj eval) :=
  (at_curry _ _).trans (congrArg eval.comp shift_zero)

theorem route_one : Action.finish.comp route.{u} = Action.finish.comp baseArrow :=
  (at_curry _ _).trans (congrArg eval.comp shift_one)

def args : Hom E.{u} Action.initialData :=
  Sec.extend route ⟨(decode eval).tag,route_zero.symm⟩

theorem starts : args.comp beginAt.{u} = input (.id _) := by
  have k : shift.comp (Families.over beginAt.{u} intervalObject) =
      Families.over (proj Action.start) intervalObject := by
    apply Hom.ext
    intro m n z
    exact Prod.ext rfl (Transfer.Arrow.ext fun i => max_eq_right (Fin.zero_le _))
  have h : route.comp beginAt.{u} = proj Action.start :=
    (curry_pre beginAt _).symm.trans ((congrArg curry (congrArg eval.comp k)).trans
      ((curry_pre _ _).trans (congrArg (fun d => Hom.comp d (proj _)) (curry_uncurry _))))
  exact Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at h z) rfl)

def constLift := curry ((decode Action.finish.{u}).tag.comp (fst _ intervalObject))

theorem ends : Action.arrowsToInputs.comp constLift.{u} = args.comp endAt := by
  have k : shift.comp (Families.over endAt.{u} intervalObject) =
      (pinAt _ 1).comp ((proj Action.finish).comp (fst _ _)) := by
    apply Hom.ext
    intro m n z
    exact Prod.ext rfl (Transfer.Arrow.ext fun i => max_eq_left (Fin.le_last _))
  have h : route.comp endAt.{u} = (postAt _ pointed).comp constLift :=
    (curry_pre endAt _).symm.trans (congrArg curry (congrArg eval.comp k))
  exact Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at h.symm z) (Hom.at (at_curry _ 0) z))

theorem solution :
    ∃ l : Hom E.{u} (Double.power intervalObject (Sec.context generic tests.inclusion)),
      Action.arrowsToInputs.comp l = args ∧
      l.comp beginAt = Action.chosen.comp (input (.id _)) ∧ l.comp endAt = constLift :=
  fill_pair mono Action.trivial args _ _
    ((congrArg (fun z => Hom.comp z (input (.id _))) Action.chosen_lies).trans starts.symm) ends

def carry := (atEnd _ 1).comp (Classical.choose solution.{u})

theorem carry_over : pointed.comp carry.{u} = Action.finish.comp baseArrow :=
  (congrArg (fun d => Action.finish.comp ((Sec.drop _ _).comp d))
    (Classical.choose_spec solution).1).trans route_one

theorem carry_zero : raw.comp (carry.comp beginAt.{u}) =
    (elt Action.finish).comp (read Action.comparison) :=
  (congrArg (fun d => raw.comp ((atEnd _ 1).comp d))
    (Classical.choose_spec solution).2.1).trans (computes (.id _)).symm

theorem carry_one : carry.comp endAt.{u} = (decode Action.finish).tag :=
  (congrArg (atEnd _ 1).comp (Classical.choose_spec solution).2.2).trans (at_curry _ 1)

end Sweep

end
end RSTT.Simplicial.DirectedUniverse.Inverse
