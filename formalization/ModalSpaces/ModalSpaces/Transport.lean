import ModalSpaces.Products

/-!
# When the index is itself covariant

For a left fibration, uniform backward lifting is equivalent to invertibility
of its forward transport. The comparison is the actual map over the whole
arrow object of the base. Its source and target are the pullbacks at 0
and 1, respectively.
-/
open CategoryTheory HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Transfer.Geometric Families.Covariant Inverse
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

namespace Transport
variable {E B X : Double.{u}} {p : Hom E B}

abbrev Lines (B : Double.{u}) := Double.power intervalObject B
abbrev Outputs (p : Hom E B) := Sec.context p (atEnd B 1)
def finish (p : Hom E B) : Hom (Lines E) (Outputs p) :=
  Sec.extend (postAt intervalObject p) ⟨atEnd E 1,rfl⟩

structure Forward (p : Hom E B) where
  lift : Hom (Inputs p) (Lines E)
  along : (a29 p).comp lift = .id _

structure Reverse (p : Hom E B) where
  lift : Hom (Outputs p) (Lines E)
  along : (finish p).comp lift = .id _

def go (s : Forward p) : Hom (Inputs p) (Outputs p) := (finish p).comp s.lift
def back (r : Reverse p) : Hom (Outputs p) (Inputs p) := (a29 p).comp r.lift

theorem go_over (s : Forward p) :
    (Sec.drop p (atEnd B 1)).comp (go s) = Sec.drop p (atEnd B 0) :=
  congrArg (Sec.drop p (atEnd B 0)).comp s.along

theorem back_over (r : Reverse p) :
    (Sec.drop p (atEnd B 0)).comp (back r) = Sec.drop p (atEnd B 1) :=
  congrArg (Sec.drop p (atEnd B 1)).comp r.along

theorem section_of_triv {q : Hom E B} (h : Triv q) :
    ∃ s : Hom B E, q.comp s = .id _ := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  have hq : Fib q :=
    (c.fib _).mp ((mem_trivialFibrations_iff _).mp ((c.triv _).mpr h)).1
  obtain ⟨s,_,e,_⟩ := (criterion hq (Vertical.valid hq)).mp h
  exact ⟨s,e⟩

theorem starts (hp : IsReedyLeftFibration (map p)) : Triv (a29 p) :=
  (a29_test p hp.1).mpr hp

theorem forward (hp : IsReedyLeftFibration (map p)) : Nonempty (Forward p) := by
  obtain ⟨s,e⟩ := section_of_triv (starts hp)
  exact ⟨s,e⟩

theorem reverse_iff : Backward p ↔ Nonempty (Reverse p) := by
  constructor
  · intro h
    let k := Sec.drop p (atEnd B 1)
    obtain ⟨l,a,b⟩ := h (Outputs p) (Sec.var p (atEnd B 1)).map (uncurry k)
      (Sec.var p _).lies
    have u : (postAt intervalObject p).comp (curry l) = k :=
      (congrArg curry b).trans (curry_uncurry _)
    exact ⟨curry l,Hom.ext fun x => Subtype.ext
      (Prod.ext (Hom.at u x) (Hom.at ((at_curry l 1).trans a) x))⟩
  · rintro ⟨r⟩ X g f e
    let y := Sec.extend (p := p) (a := atEnd B 1)
      (curry f) ⟨g,e.trans (at_curry f 1).symm⟩
    have k : (finish p).comp (r.lift.comp y) = y :=
      congrArg (fun d => Hom.comp d y) r.along
    exact ⟨uncurry (r.lift.comp y),
      congrArg (Sec.var p (atEnd B 1)).map.comp k,
      (congrArg uncurry (congrArg (Sec.drop p (atEnd B 1)).comp k)).trans
        (uncurry_curry f)⟩

theorem right_inverse (hp : IsReedyLeftFibration (map p)) (s : Forward p) (r : Reverse p) :
    Nonempty (Deformation ((go s).comp (back r)) (.id _)) := by
  have h : (a29 p).comp (s.lift.comp (back r)) = (a29 p).comp r.lift :=
    congrArg (fun d => Hom.comp d (back r)) s.along
  obtain ⟨k,_⟩ := Deformation.connect (starts hp) h
  exact ⟨(finish p).comp k.run,congrArg (finish p).comp k.start,
    (congrArg (finish p).comp k.finish).trans r.along⟩

/-- Restrict an arrow to its prefix ending at t. -/
private def prefixAt (X : Double.{u}) :
    Hom (prod (prod X intervalObject) intervalObject) (prod X intervalObject) where
  app z := (z.1.1,⟨fun i => min (z.1.2.fn i) (z.2.fn i), fun h =>
    min_le_min (z.1.2.mono h) (z.2.mono h)⟩)
  nat _ _ _ := rfl

private theorem full (X : Double.{u}) : (prefixAt X).comp (pinAt _ 1) = .id _ :=
  Hom.ext fun _ => Prod.ext rfl (Transfer.Arrow.ext fun _ => min_eq_left (Fin.le_last _))

private theorem at_one (X : Double.{u}) :
    (prefixAt X).comp (over (pinAt X 1) intervalObject) = .id _ :=
  Hom.ext fun _ => Prod.ext rfl (Transfer.Arrow.ext fun _ => min_eq_right (Fin.le_last _))

private theorem at_zero (X : Double.{u}) :
    (prefixAt X).comp (over (pinAt X 0) intervalObject) =
      (prefixAt X).comp (pinAt _ 0) :=
  Hom.ext fun _ => Prod.ext rfl (Transfer.Arrow.ext fun _ =>
    (min_eq_left (Fin.zero_le _)).trans (min_eq_right (Fin.zero_le _)).symm)

private theorem constant (X : Double.{u}) :
    (prefixAt X).comp (pinAt _ 0) = (pinAt X 0).comp (fst _ _) :=
  Hom.ext fun _ => Prod.ext rfl (Transfer.Arrow.ext fun _ => min_eq_right (Fin.zero_le _))

/-- Lift all prefixes backwards from the prescribed values of a forward
lift. The bottom and left sides lie over a constant base arrow and have
the same start, hence their ends agree by a vertical homotopy. -/
theorem left_inverse (hp : IsReedyLeftFibration (map p)) (s : Forward p) (r : Reverse p) :
    Nonempty (Deformation ((back r).comp (go s)) (.id _)) := by
  let A := Inputs p
  let b := Sec.drop p (atEnd B 0)
  let f := (uncurry b).comp (prefixAt A)
  have hf : p.comp (uncurry s.lift) = (atEnd B 1).comp (curry f) :=
    (congrArg uncurry (go_over s)).trans
      ((congrArg (uncurry b).comp (full A).symm).trans (at_curry f 1).symm)
  let y := Sec.extend (p := p) (a := atEnd B 1) (curry f) ⟨uncurry s.lift,hf⟩
  have y1 : y.comp (pinAt A 1) = go s := by
    have e : (curry f).comp (pinAt A 1) = b := (curry_pre _ f).symm.trans
      ((congrArg curry (congrArg (uncurry b).comp (at_one A))).trans (curry_uncurry _))
    exact Hom.ext fun x => Subtype.ext
      (Prod.ext (Hom.at (e.trans (go_over s).symm) x) rfl)
  let h := uncurry (r.lift.comp y)
  have rh : (finish p).comp (r.lift.comp y) = y :=
    congrArg (fun d => Hom.comp d y) r.along
  have hh : p.comp h = f :=
    (congrArg uncurry (congrArg (Sec.drop p (atEnd B 1)).comp rh)).trans (uncurry_curry f)
  let c := h.comp (pinAt _ 0)
  let d := h.comp (over (pinAt A 0) intervalObject)
  have base_c : p.comp c = f.comp (pinAt _ 0) :=
    congrArg (fun z => Hom.comp z (pinAt _ 0)) hh
  have base_d : p.comp d = f.comp (pinAt _ 0) :=
    (congrArg (fun z => Hom.comp z (over (pinAt A 0) intervalObject)) hh).trans
      (congrArg (uncurry b).comp (at_zero A))
  have eq : (a29 p).comp (curry c) = (a29 p).comp (curry d) :=
    Hom.ext fun x => Subtype.ext (Prod.ext
      (Hom.at (congrArg curry (base_c.trans base_d.symm)) x)
      (Hom.at ((at_curry c 0).trans (at_curry d 0).symm) x))
  obtain ⟨k,hk⟩ := Deformation.connect (starts hp) eq
  let π := fst A Vertical.interval
  let v := (atEnd E 1).comp k.run
  have hv : p.comp v = (atEnd B 0).comp (b.comp π) := by
    have t : p.comp (c.comp (pinAt A 1)) = (atEnd B 0).comp b :=
      congrArg (fun z => Hom.comp z (pinAt A 1))
        (base_c.trans (congrArg (uncurry b).comp (constant A)))
    exact (congrArg (fun u => (atEnd B 1).comp ((Sec.drop p (atEnd B 0)).comp u)) hk).trans
      (congrArg (fun z => Hom.comp z π)
        ((congrArg p.comp (at_curry c 1)).trans t))
  let w := Sec.extend (p := p) (a := atEnd B 0) (b.comp π) ⟨v,hv⟩
  have c1 : c.comp (pinAt A 1) = (atEnd E 0).comp (r.lift.comp (go s)) :=
    congrArg ((atEnd E 0).comp r.lift).comp y1
  have d1 : d.comp (pinAt A 1) = (Sec.var p (atEnd B 0)).map :=
    (congrArg (fun t => Hom.comp t (pinAt A 0))
      (congrArg (Sec.var p (atEnd B 1)).map.comp rh)).trans
        (congrArg (Sec.var p (atEnd B 0)).map.comp s.along)
  refine ⟨w, Hom.ext fun x => Subtype.ext (Prod.ext ?_ ?_),
    Hom.ext fun x => Subtype.ext (Prod.ext rfl ?_)⟩
  · exact Hom.at ((go_over s).symm.trans
      (congrArg (fun t => Hom.comp t (go s)) (back_over r).symm)) x
  · exact Hom.at ((congrArg (atEnd E 1).comp k.start).trans ((at_curry c 1).trans c1)) x
  · exact Hom.at ((congrArg (atEnd E 1).comp k.finish).trans ((at_curry d 1).trans d1)) x

theorem weak (hp : IsReedyLeftFibration (map p)) (s : Forward p) (r : Reverse p) :
    Levelwise (go s) :=
  Deformation.weak (Classical.choice (left_inverse hp s r))
    (Classical.choice (right_inverse hp s r))

end Transport
end
end RSTT.Simplicial.DirectedUniverse.Modal
