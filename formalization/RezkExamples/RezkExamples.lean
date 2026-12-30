import RezkExamples.Ordinary
import DirectedUniverse.Obstruction
import DirectedUniverse.Action

/-! The classifier is Rezk but fails the discreteness test at every size.
The edge from the empty fiber to the singleton fiber has no reverse. -/

open LeanFormalizations.CompleteSegalSpaces
open RSTT.RezkComparison

namespace RSTT.Simplicial.Split.RezkExamples
open Transfer Transfer.Double Transfer.Reedy
open RSTT.ClassifyingDiagram.Pointed (Size All)
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 140000
set_option maxRecDepth 4096

namespace Witness
open DirectedUniverse DirectedUniverse.Obstruction
open Families Families.Universe Families.Covariant Transfer.Geometric Parameter Parameter.Pasting

/-- The family supported at the final vertex passes both lifting tests.
A monotone map that starts at 1 is constantly 1. -/
theorem final_pass : tests.Pass (vertex 1) := by
  rintro (j|⟨m,n⟩)
  · exact (horns_iff _).mpr (horns_at 1) j
  · change Lifts (faceMap m n) (vertex 1)
    intro a b h
    let z : (DirectedUniverse.face m n).level 0 0 := ⟨(constAt 0,constAt 0),.inl (fun _ => rfl)⟩
    let t : Transfer.Arrow m 1 := b.app (top m n)
    have e : constAt (m := 0) (1 : Fin 2) = t.comp (constAt 0) :=
      (Hom.at h z).trans (b.nat (constAt 0) (constAt 0) (top m n))
    have ei : (1 : Fin 2) = t 0 := congrArg (fun r : Transfer.Arrow 0 1 => r 0) e
    have et : constAt 1 = t := by
      apply Transfer.Arrow.ext
      intro i
      have hi := t.mono (Fin.zero_le i)
      rw [← ei] at hi
      exact (show ∀ k : Fin 2, 1 ≤ k → 1 = k by decide) _ hi
    refine ⟨Families.unique _, rfl, Hom.ext ?_⟩
    intro i j r
    exact (congrArg (intervalObject.pull r.1 r.2) et).trans
      (b.nat r.1 r.2 (top m n)).symm

def arrow : Classification (vertex 1) pointed.{u} :=
  tests.classify (show Presentation.{u} (vertex 1) from (direct (vertex 1)).lift) final_pass

/-- Forward transport for an arbitrary path of codes. -/
theorem along (b : Hom intervalObject Spaces.{u}) (s : Sec pointed (b.comp (vertex 0))) :
    Nonempty (Sec pointed (b.comp (vertex 1))) := by
  let q : Hom Families.one Action.arrows.{u} := curry (b.comp (snd Families.one intervalObject))
  have e (i : Fin 2) : (atEnd _ i).comp q = b.comp (vertex i) :=
    at_curry (b.comp (snd Families.one intervalObject)) i
  let z : Sec pointed (Action.start.comp q) := ⟨s.map, s.lies.trans (e 0).symm⟩
  let y := Action.value.pull (Sec.extend q z)
  exact ⟨⟨y.map, y.lies.trans (e 1)⟩⟩

theorem noBack (b : Hom intervalObject Spaces.{u})
    (l : b.comp (vertex 0) = arrow.name.comp (vertex 1))
    (r : b.comp (vertex 1) = arrow.name.comp (vertex 0)) : False := by
  have t : Sec pointed (arrow.name.comp (vertex 1)) :=
    arrow.encode (a := vertex 1) ⟨.id _,rfl⟩
  obtain ⟨y⟩ := along b ⟨t.map,t.lies.trans l.symm⟩
  let x : Sec (vertex 1) (vertex 0) :=
    arrow.decode ⟨y.map,y.lies.trans r⟩
  exact (by decide : (1 : Fin 2) ≠ 0)
    (congrArg (fun f : Transfer.Arrow 0 1 => f 0) (Hom.at x.lies (m := 0) (n := 0) ()))

abbrev line : Double.Equiv intervalObject Line := liftIso (Simplex.iso 1)

theorem low : line.hom.comp (vertex 0) = Pasting.start := by
  apply Hom.ext
  intro m n x
  let i := constAt (m := m) (0 : Fin 1)
  exact (line.hom.nat i (.id n) (constAt 0)).trans
    (congrArg (Line.pull i (.id n)) (Subtype.ext rfl) |>.trans (Pasting.start.nat i (.id n) ()).symm)

theorem high : line.hom.comp (vertex 1) = Pasting.finish := by
  apply Hom.ext
  intro m n x
  let i := constAt (m := m) (0 : Fin 1)
  exact (line.hom.nat i (.id n) (constAt 1)).trans
    (congrArg (Line.pull i (.id n)) (Subtype.ext rfl) |>.trans (Pasting.finish.nat i (.id n) ()).symm)

def uniqueAt (Y : Double.{0}) : Hom Y Split.terminal.{u} :=
  ⟨fun _ => PUnit.unit, fun _ _ _ => rfl⟩

/-- Read the 12 side of the left triangle at the chosen edge. -/
theorem reverse {X : Double.{u}} (s : Classified.Section (Pasting.Finite.edge X))
    (a : Hom intervalObject X) :
    ∃ b : Hom intervalObject X, b.comp (vertex 0) = a.comp (vertex 1) ∧
      b.comp (vertex 1) = a.comp (vertex 0) := by
  obtain ⟨k,h⟩ := s
  let W := Split.terminal.{u}
  let p : Pasting.Path W X := a.comp (line.inv.comp (snd W Line))
  let d := Pasting.Finite.equiv W X (k.comp (curry p))
  have ep : d.e = p := by
    refine (Pasting.Finite.edge_at (k.comp (curry p))).symm.trans ?_
    change uncurry (((Pasting.Finite.edge X).comp k).comp (curry p)) = p
    rw [h]
    exact uncurry_curry p
  let j : Hom intervalObject (prod W Line) := pair (uniqueAt _) line.hom
  have fv : j.comp (vertex 0) = (pin W Pasting.start).comp (uniqueAt Families.one) :=
    Hom.ext fun x => Prod.ext rfl (Hom.at low x)
  have lv : j.comp (vertex 1) = (pin W Pasting.finish).comp (uniqueAt Families.one) :=
    Hom.ext fun x => Prod.ext rfl (Hom.at high x)
  have un : p.comp j = a := Hom.ext fun x => congrArg a.app (line.left x)
  refine ⟨d.l12.comp j, ?_, ?_⟩
  · refine (congrArg d.l12.comp fv).trans ?_
    have g : src d.l12 = tgt p := d.src_l12.trans (congrArg tgt ep)
    exact (congrArg (fun f => Hom.comp f (uniqueAt Families.one)) g).trans
      ((congrArg p.comp lv.symm).trans (congrArg (fun f => Hom.comp f (vertex 1)) un))
  · refine (congrArg d.l12.comp lv).trans ?_
    have g : tgt d.l12 = src p := d.tgt_l12.trans (congrArg src ep)
    exact (congrArg (fun f => Hom.comp f (uniqueAt Families.one)) g).trans
      ((congrArg p.comp fv.symm).trans (congrArg (fun f => Hom.comp f (vertex 0)) un))

theorem noSection : ¬ Classified.Section (Pasting.Finite.edge Spaces.{u}) := by
  intro s
  obtain ⟨b,l,r⟩ := reverse s arrow.name
  exact noBack b l r

theorem noLifts : ¬ IsReedyTrivialFibration (map (Pasting.Finite.edge Spaces.{u})) :=
  fun h => noSection (Classified.sectionOfTriv h)

theorem notGroup : ¬ Classified.Group Spaces.{u} :=
  fun h => noSection ((Classified.edge_group DirectedUniverse.fibrant Completeness.css).mpr h)

/-- The horizontal simplicial set of vertical vertices is not a Kan complex. -/
theorem notKan : ¬ (rowZero.obj (obj Spaces.{u})).KanComplex :=
  fun h => notGroup (Classified.forward DirectedUniverse.fibrant
    (Groupoidal.discrete Completeness.css h)).2

end Witness

theorem spacesDistinction :
    RealizesRezk DirectedUniverse.fibrant.{u} ∧
    ¬ RealizesDiscrete DirectedUniverse.fibrant.{u} ∧
    ¬ RealizesInverses DirectedUniverse.fibrant.{u} := by
  refine ⟨spaces, ?_, ?_⟩
  · intro d
    exact Witness.notGroup (Classified.forward DirectedUniverse.fibrant
      ((Classified.discrete_iff DirectedUniverse.fibrant).mp d)).2
  · intro h
    exact Witness.notGroup ((inverses DirectedUniverse.fibrant DirectedUniverse.Completeness.css).mp h)

end
end RSTT.Simplicial.Split.RezkExamples
