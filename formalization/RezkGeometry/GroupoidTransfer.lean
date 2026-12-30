import GroupoidTransfer.Local

/-! The internal proof of RS 10.10 with real sections for the finite
extensionality assumptions. Both fields share a single Segal structure. -/
namespace RSTT.Simplicial.Split.External
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open RSTT.RezkComparison
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable {L : Open.Profile} {M : Open.Model.{u} L} {n m : Nat}
  {B : Base (language L) n} {Γ : Ctx sig n m}
  {A D H : Ty sig n m} {f g c x y a : Tm sig n m}

namespace Real

theorem productContr (t : IsType B Γ A) (u : IsType B Γ D)
    (v : Real M B Γ A.isContr) (w : Real M B Γ D.isContr) :
    Real M B Γ (Ty.sigma A (D.sub TSub.shift)).isContr := by
  let k := u.isContr.wk t.isContr
  refine two (Derivation.sigmaF t (u.wk t)).isContr t.isContr u.isContr v w ?_
  have l := t.isContr.newest.wk k
  have r := k.newest
  simp only [Judgment.sub,Ty.isContr_sub] at l r
  simp only [Ty.isContr_sub,Ty.sub,Ty.shift_sub]
  exact DependentTriangle.sigmaContr l.witness (r.witness.weakenContr l.witness.center.regular.out)

/-- RS 10.2. First extract the common inverse of 10.1. Precomposition
and postcomposition each have two pointwise cancellation laws. -/
theorem inverseContr (s : HasType B Γ c (isSegal A)) (e : Edge B Γ A x y f)
    (u : HasType B Γ a (Internal.bi A c x y f)) :
    Real M B Γ (Internal.bi A c x y f).isContr := by
  let r := Internal.common s e u
  let p := r.forward.src
  let q := r.forward.tgt
  let l := Composition.preTyped ⟨p,q,p,s⟩ r.forward.arrow
  let l' := Composition.preTyped ⟨q,p,p,s⟩ r.backward.arrow
  let j := Composition.postTyped ⟨q,p,q,s⟩ r.forward.arrow
  let j' := Composition.postTyped ⟨q,q,p,s⟩ r.backward.arrow
  exact productContr (l.fiber (idEdge p).arrow) (j.fiber (idEdge q).arrow)
    (cancelFiber l l' (r.preGeneric p) (r.flip.preGeneric p) (idEdge p).arrow)
    (cancelFiber j j' (r.postGeneric q) (r.flip.postGeneric q) (idEdge q).arrow)

/-- Abstract the local proof of 10.2 over the generic arrow, add the
result as an ordinary hypothesis and use the contraction of triples. -/
theorem based (s : HasType B Γ c (isSegal A))
    (d : Witness B Γ (isDiscrete A)) (p : HasType B Γ x A) :
    Real M B Γ (Internal.based A c x).isContr := by
  let t := p.regular.out
  let u := outForm p
  have e := u.newest
  have q := (s.wk t).wk u
  rw [outgoing,hom_sub] at e
  simp only [Judgment.sub,isSegal_sub] at q
  let i := Edge.mk ((p.wk t).wk u) (t.newest.wk u) e
  let h := Derivation.piF t (.piF u (Internal.fieldForm s p).isContr)
  let z := Derivation.sigmaF t (Internal.fromForm s p)
  refine withTerm z.isContr h (abstractPi t (abstractPi u
    (inverseContr q i (Internal.generic s d p).typed))) ?_
  have r := h.newest
  rw [Ty.sub,Ty.sub,Ty.isContr_sub] at r
  have o := (outContr d p).weakenContr h
  rw [Ty.sub] at o
  rw [Ty.isContr_sub]
  change Contr _ _ ((Triples.nested A (outgoing A x) (Internal.atEdge A c x)).sub TSub.shift)
  rw [Triples.nested_shift]
  exact Triples.contract o r.expand.expand.witness

theorem complete (s : HasType B Γ c (isSegal A)) (d : Witness B Γ (isDiscrete A)) :
    Real M B Γ (Internal.complete A c) := by
  let t := d.typed.regular.out.openPi.1
  have k := d.wk t
  have q := s.wk t
  rw [isDiscrete_sub] at k
  rw [Judgment.sub,isSegal_sub] at q
  exact abstractPi t (based q k t.newest)

theorem withSegal (t : IsType B Γ A) (s : HasType B Γ c (isSegal A))
    (d : Witness B Γ (isDiscrete A)) : Real M B Γ (Internal.groupoidal A) := by
  let h := Internal.completeForm t s
  refine withTerm (Fillers.groupForm t) h (complete s d) ?_
  have k := h.newest
  have q := s.wk h
  have a := (Internal.all s d).wk h
  rw [Internal.complete_sub] at k
  rw [Judgment.sub,isSegal_sub] at q
  rw [Internal.every_sub] at a
  rw [Fillers.groupoidal_sub]
  exact Fillers.pairGroup (t.wk h) q k.witness a

/-- Discreteness implies completeness and invertibility of all arrows.
Every use of an extensionality hypothesis is discharged locally. -/
theorem forward (t : IsType B Γ A) (d : Real M B Γ (isDiscrete A)) :
    Real M B Γ (Internal.groupoidal A) := by
  let h := discreteForm t
  refine discharge (Fillers.groupForm t) h d ?_
  have b := h.newest
  rw [isDiscrete_sub] at b
  rw [Fillers.groupoidal_sub]
  let u := t.wk h
  let k := segalForm u
  refine discharge (Fillers.groupForm u) k (discreteSegal b.witness) ?_
  have q := k.newest
  have a := b.witness.wk k
  rw [isSegal_sub] at q
  rw [isDiscrete_sub] at a
  rw [Fillers.groupoidal_sub]
  exact withSegal (u.wk k) q a

/-- The reverse implication interprets the original strict retraction. -/
theorem backward (t : IsType B Γ A) (r : Real M B Γ (Internal.groupoidal A)) :
    Real M B Γ (isDiscrete A) := by
  let h := Fillers.groupForm t
  refine withTerm (discreteForm t) h r ?_
  have u := h.newest
  rw [Fillers.groupoidal_sub] at u
  rw [isDiscrete_sub]
  exact Internal.backward u.witness

theorem theorem1010 (t : IsType B Γ A) :
    Real M B Γ (isDiscrete A) ↔ Real M B Γ (Internal.groupoidal A) :=
  ⟨forward t,backward t⟩

/-- Pass to independent inverse diagrams over all arrows. The new
presentation keeps the two candidate inverses separate. -/
theorem group_iff (t : IsType B Γ A) :
    Real M B Γ (Internal.groupoidal A) ↔
      Real M B Γ (Internal.rezk A) ∧ Real M B Γ (Fillers.allData A) := by
  let h := Fillers.groupForm t
  let k := Internal.rezkForm t
  let z := Fillers.allForm t
  constructor
  · intro v
    have r := h.newest
    rw [Fillers.groupoidal_sub] at r
    refine ⟨withTerm k h v ?_,withTerm z h v ?_⟩
    · rw [Internal.rezk_sub]
      exact Fillers.forgetEvery (t.wk h) r.witness
    · rw [Fillers.allData_sub]
      exact Fillers.forgetAll (t.wk h) r.witness
  · rintro ⟨v,w⟩
    refine two h k z v w ?_
    let a := z.wk k
    have r := k.newest.wk a
    let Δ := (Γ.snoc (Internal.rezk A)).snoc ((Fillers.allData A).sub TSub.shift)
    have q : HasType B Δ (.var 0) (((Fillers.allData A).sub TSub.shift).sub TSub.shift) := a.newest
    simp only [Judgment.sub,Internal.rezk_sub] at r
    simp only [Fillers.allData_sub] at q
    simp only [Fillers.groupoidal_sub]
    exact Fillers.makeGroup ((t.wk k).wk a) r.witness q.witness

end Real

end
end RSTT.Simplicial.Split.External
