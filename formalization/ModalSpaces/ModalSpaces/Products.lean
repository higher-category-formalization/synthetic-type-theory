import DirectedTriangle.Constant
import DirectedUniverse.Variance

/-!
# Dependent products along a display with backward lifts

The codomain over the total space is covariant. The domain need only be
a Reedy fibration admitting lifts from the final endpoint, uniformly over
parameters. The contraction of a horizontal simplex to its initial vertex
lifts backwards in the domain. Sliding the partial section forwards in
the codomain then solves the extension problem for the product.
-/
open CategoryTheory
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Transfer.Geometric Triangle
universe u v w
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {B E Y W : Double.{u}} {p : Hom E B} {q : Hom Y E}

/-- Uniformity in arbitrary probes matters. Pointwise surjectivity of
transport at the vertices alone is insufficient. -/
def Backward (p : Hom E B) : Prop :=
  ∀ X : Double.{u}, Lifts (pinAt X 1) p

theorem Backward.projection (B K : Double.{u}) : Backward (fst B K) := by
  intro X g h e
  exact ⟨pair h ((snd _ _).comp (g.comp (fst _ _))),
    Hom.ext fun x => Prod.ext (Hom.at e.symm x) rfl, rfl⟩

theorem Backward.pull (hp : Backward p) (f : Hom W B) : Backward (Sec.drop p f) := by
  intro X g h e
  obtain ⟨a, ha, hb⟩ := hp X ((Sec.var p f).map.comp g) (f.comp h)
    ((congrArg (fun z => Hom.comp z g) (Sec.var p f).lies).trans (congrArg f.comp e))
  exact ⟨Sec.extend h ⟨a,hb⟩, Hom.ext fun x =>
    Subtype.ext (Prod.ext (Hom.at e.symm x) (Hom.at ha x)), rfl⟩

theorem Backward.comp (hp : Backward p) (hq : Backward q) : Backward (p.comp q) := by
  intro X g h e
  obtain ⟨a, ha, hb⟩ := hp X (q.comp g) h e
  obtain ⟨b, hc, hd⟩ := hq X g a ha.symm
  exact ⟨b,hc,(congrArg p.comp hd).trans hb⟩

section Slide
variable {m n : ℕ} (a : Hom (rectangle m n) B)

private abbrev Whole (p : Hom E B) := Sec.context p a
private abbrev Part (p : Hom E B) := Sec.context p (a.comp (faceMap m n))
private abbrev inc (p : Hom E B) := Split.lift p a (faceMap m n)
private abbrev forget (p : Hom E B) := (Sec.var p a).map

private theorem mono (p : Hom E B) : Mono (map (inc a p)) := by
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro i
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro j
  apply (mono_iff_injective _).mpr
  intro x y e
  have h := congrArg Subtype.val e
  have k := congrArg Prod.snd h
  exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst h)) k)

private def motion (p : Hom E B) :
    Hom (prod (Whole a p) intervalObject) (rectangle m n) where
  app z := (Constant.moveAux m z.1.val.1.1 z.2,z.1.val.1.2)
  nat _ _ _ := rfl

private def start (p : Hom E B) : Hom (Whole a p) (face m n) where
  app z := ⟨(constAt 0,z.val.1.2),.inl fun _ => rfl⟩
  nat _ _ _ := rfl

private def stay (p : Hom E B) : Hom (prod (Part a p) intervalObject) (face m n) where
  app z := ⟨(Constant.moveAux m z.1.val.1.val.1 z.2,z.1.val.1.val.2),
    z.1.val.1.property.imp_left (fun h i => by
      dsimp [Constant.moveAux]
      split
      · rfl
      · exact h i)⟩
  nat _ _ _ := rfl

theorem face_extension (hp : Backward p) (hq : tests.Pass q) :
    Lifts (faceMap m n) (dependent p q) := by
  intro s t h
  let z : Sec (dependent p q) (t.comp (faceMap m n)) := ⟨s,h⟩
  let i := inc t p
  obtain ⟨action,last,lies⟩ := hp (Whole t p) (forget t p) (t.comp (motion t p))
    (Sec.var p t).lies
  let first : Hom (Whole t p) (Part t p) := Sec.extend (start t p)
    ⟨action.comp (pinAt _ 0), congrArg (fun d => Hom.comp d (pinAt _ 0)) lies⟩
  let part : Hom (prod (Part t p) intervalObject) (Part t p) := Sec.extend (stay t p)
    ⟨action.comp (over i intervalObject), congrArg (fun d => Hom.comp d (over i intervalObject)) lies⟩
  have e : part.comp (pinAt _ 1) = .id _ :=
    Hom.ext fun x => Subtype.ext (Prod.ext rfl (Hom.at last (i.app x)))
  let y := untranspose z
  obtain ⟨l,hl,el⟩ := Constant.slide (mono t p) hq action
    (y.map.comp first) (congrArg (fun d => Hom.comp d first) y.lies)
    (y.map.comp part) (congrArg (fun d => Hom.comp d part) y.lies) rfl
  let v : Body q p t := ⟨l,hl.trans last⟩
  have k : v.pull i = y := Sec.ext (el.trans (congrArg y.map.comp e))
  exact ⟨(transpose v).map, congrArg Sec.map ((transpose_pull v _).symm.trans
    ((congrArg transpose k).trans (eta z))), (transpose v).lies⟩

end Slide

theorem product_left (hp : Fib p) (back : Backward p) (hq : tests.Pass q) :
    tests.Pass (dependent p q) := by
  rintro (j|⟨m,n⟩)
  · exact (horns_iff _).mpr ((hornTest _).mpr
      (dependent_fib hp ((test_iff _).mp hq).1)) j
  · exact face_extension back hq

theorem product_fibration (hp : Fib p) (back : Backward p)
    (hq : IsReedyLeftFibration (map q)) :
    IsReedyLeftFibration (map (dependent p q)) :=
  (test_iff _).mp (product_left hp back ((test_iff _).mpr hq))

def product_classification (hp : Fib p) (back : Backward p) (hq : tests.Pass q)
    (s : Presentation.{v} p) (t : Presentation.{w} q) :
    Classification (dependent p q) pointed.{max v w} :=
  tests.classify (Small.product s t) (product_left hp back hq)

/-- The family supported at 0 passes the variance restriction, although
it cannot be a space code over the whole interval. -/
theorem supported_at_start : Backward Obstruction.p := by
  intro X v h e
  refine ⟨unique _, rfl, Hom.ext ?_⟩
  rintro m n ⟨z,t⟩
  change Transfer.Arrow m 1 at t
  apply Transfer.Arrow.ext
  intro i
  let w := X.pull (constAt (m := 1) i) (.id n) z
  let y : Transfer.Arrow 1 1 := h.app (m := 1) (n := n) (w, Transfer.Arrow.id 1)
  have at1 : y 1 = 0 := by
    let j := constAt (m := 0) (d := 1) 1
    have a := h.nat j (.id n) (w, Transfer.Arrow.id 1)
    have b := Hom.at e (X.pull j (.id n) w)
    exact congrArg (fun r : Transfer.Arrow 0 1 => r 0) (a.symm.trans b.symm)
  /- Compare the vertex at t(i) with the terminal vertex. -/
  let k := constAt (m := 0) (t i)
  let l := constAt (m := 0) i
  have a := h.nat k (.id n) (w, Transfer.Arrow.id 1)
  have b := h.nat l (.id n) (z,t)
  have c : X.pull k (.id n) w = X.pull l (.id n) z :=
    X.comp (constAt i) (.id n) k (.id n) z
  have z0 : (prod X intervalObject).pull k (.id n) (w, Transfer.Arrow.id 1) =
      (prod X intervalObject).pull l (.id n) (z,t) := Prod.ext c rfl
  have d : y (t i) = (show Transfer.Arrow m 1 from h.app (z,t)) i :=
    congrArg (fun r : Transfer.Arrow 0 1 => r 0)
      (a.symm.trans ((congrArg h.app z0).trans b))
  exact (le_antisymm ((y.mono (Fin.le_last (t i))).trans at1.le) (Fin.zero_le _)).symm.trans d

theorem negative_domain {T : Double.{0}} {q : Hom T Families.one} (hq : tests.Pass q) :
    ¬ tests.Pass Obstruction.p ∧ tests.Pass (dependent Obstruction.p q) :=
  ⟨Obstruction.fails,product_left Obstruction.fib supported_at_start hq⟩

theorem not_backward : ¬ Backward Variance.A := by
  intro h
  let g : Hom (prod Families.one intervalObject) intervalObject := snd _ _
  obtain ⟨l,_,e⟩ := h Families.one (.id _) g rfl
  exact (by decide : (1 : Fin 2) ≠ 0)
    (congrArg (fun t : Transfer.Arrow 0 1 => t 0) (Hom.at e (m := 0) (n := 0) ((),constAt 0)))

end
end RSTT.Simplicial.DirectedUniverse.Modal
