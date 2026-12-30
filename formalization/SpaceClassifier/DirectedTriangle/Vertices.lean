import DirectedTriangle.Recovery

/-! On each vertex, both alignment and sweeps preserve the elements exactly. -/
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


variable (s : Bool) {m n : ℕ}

theorem low_mark (z : (E.{u} s).level m n) (h : z.val.1.2.u = constAt 0) :
    (marked s).app z = assembly.tag.app
      ((first (next f g)).app ((inner s).app ⟨z,h⟩)) := by
  refine congrArg assembly.tag.app ((first_eq ((outer s).app z) h).symm.trans ?_)
  exact congrArg ((first (next f g)).comp (inner s)).app (Subtype.ext ((E s).id z))

theorem high_raw (z : (E.{u} s).level m n) (h : z.val.1.2.t = constAt 1) :
    (raw.comp (carry s)).app z = z.val.2 := by
  obtain ⟨⟨⟨x,y⟩,v⟩,e⟩ := z
  have hs : y = (side s).app (n := n) y.u := Position.ext h rfl
  generalize y.u = u₀ at hs
  subst y
  exact Hom.at (congrArg Inverse.raw.comp (carry_one s)) ⟨((x,u₀),v),e⟩

theorem raw_at_start (z : (E.{u} s).level m n) (h : z.val.1.2.t = constAt 0) :
    (elt (rebuilt s)).app ((recover s).app z) = z.val.2 := by
  let y : (cut (back s)).level m n := ⟨z,congrArg Position.u (at_first z.val.1.2 h)⟩
  let w : (cut (innerTime s)).level m n := ⟨y,h⟩
  have k : (inner s).app y = (first f).app ((aOut s).app w) :=
    (first_eq ((inner s).app y) h).symm.trans
      (congrArg ((first f).comp (aOut s)).app (Subtype.ext ((cut (back s)).id y)))
  have v := (congrArg (assembly.tag.comp (first (next f g))).app k).trans
    (Hom.at (Corners.tagA f g rfl rfl) ((aOut s).app w))
  have q := congrArg raw.app ((low_mark s z y.property).trans v)
  exact q

theorem raw_at_corner (z : (E.{u} s).level m n) (h : z.val.1.2 = corner s) :
    (elt (rebuilt s)).app ((recover s).app z) = z.val.2 := by
  let y : (cut (back s)).level m n := ⟨z,congrArg Position.u h⟩
  have k : (inner s).app y = (last f).app ((bOut s).app y) :=
    (last_eq ((inner s).app y) (congrArg Position.t h)).symm
  refine Eq.trans ?_ (high_raw s z (congrArg Position.t h))
  have v := congrArg raw.app ((low_mark s z y.property).trans
    ((congrArg (assembly.tag.comp (first (next f g))).app k).trans
    (Hom.at (Corners.tagB f g rfl rfl) ((bOut s).app y))))
  exact v

theorem raw_at_finish (z : (E.{u} s).level m n) (h : z.val.1.2 = terminalPt s) :
    (elt (rebuilt s)).app ((recover s).app z) = z.val.2 := by
  have k : (outer s).app z = (Corners.endCell f g).app ((cOut s).app z) :=
    (last_eq ((outer s).app z) (congrArg Position.u h)).symm.trans
      (congrArg (last (next f g)).app (Prod.ext rfl (congrArg Position.t h)))
  have t : (east s).app z = Sweep.endAt.app ⟨(((east s).app z).val.1.1,
      ((east s).app z).val.2),((east s).app z).property.trans
        (congrArg (tests.inclusion.comp Sweep.eval).app
          (show ((east s).app z).val.1 = (((east s).app z).val.1.1,constAt 1) from
            Prod.ext rfl (congrArg Position.u h)))⟩ :=
    Subtype.ext (Prod.ext (Prod.ext rfl (congrArg Position.u h)) rfl)
  refine Eq.trans ?_ (high_raw s z (congrArg Position.t h))
  refine Eq.trans (congrArg raw.app ((congrArg assembly.tag.app k).trans
    (Hom.at (Corners.tagC f g rfl rfl) ((cOut s).app z)))) ?_
  exact (congrArg (raw.comp Sweep.carry).app t).trans
    (Hom.at (congrArg Inverse.raw.comp Sweep.carry_one) _)

theorem fixed (z : (E.{u} s).level 0 n) : ((recover s).app z).val = z.val := by
  refine Prod.ext rfl ?_
  rcases vertices z.val.1.2 with e | e | e
  · exact raw_at_start s z (congrArg Position.t e)
  · exact raw_at_corner s z e
  · exact raw_at_finish s z e

theorem vertices_eq (x : (W.{u} s).level 0 n) (y : Position s 0) :
    (rebuilt s).app (x,y) = (T s).app (x,y) := by
  let z := (paramH s).app x
  rcases vertices y with rfl | rfl | rfl
  · exact Hom.at (Corners.named f g rfl rfl) (.inl (.inl z))
  · exact Hom.at (Corners.named f g rfl rfl) (.inl (.inr z))
  · exact Hom.at (Corners.named f g rfl rfl) (.inr z)

theorem bij (i : ℕ) :
    Function.Bijective (fun z : (E.{u} s).level 0 i => (recover s).app z) := by
  constructor
  · intro x y e
    exact Subtype.ext ((fixed s x).symm.trans ((congrArg Subtype.val e).trans (fixed s y)))
  · rintro ⟨⟨⟨x,y⟩,v⟩,h⟩
    let z : (E.{u} s).level 0 i :=
      ⟨((x,y),v),h.trans (congrArg tests.inclusion.app (vertices_eq s x y))⟩
    exact ⟨z,Subtype.ext (fixed s z)⟩

theorem weak : Levelwise (recover.{u} s) :=
  vertex_weak (pass (T s)) (pass (rebuilt s)) rfl (bij s)

end
end RSTT.Simplicial.DirectedUniverse.Triangle
