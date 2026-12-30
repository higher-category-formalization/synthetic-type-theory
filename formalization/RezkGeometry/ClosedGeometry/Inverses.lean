import ClosedGeometry.Faces

/-! Reconstructing the two inverse triangles in the fiber of a display.
The two choices of inverse have separate coordinates. -/
namespace RSTT.Simplicial.Split.ClosedGeometry
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open Parameter.Pasting
open Classified (Edges fits wall_iff bottomFace sideFace longFace)
open Binder
variable {W V : Double.{u}} (h : FamilyAt terminal.{u})

abbrev Arrow := Classified.Arrow
namespace Arrow
variable (a : Arrow W h.total)

abbrev back := edge h a.y a.x
abbrev down := (back h a).projection
abbrev rev := Segment.read h a.y a.x (.id _)

def leftSides : Edges (back h a).total h.total :=
  ⟨a.f.comp (over (down h a) Line),rev h a,a.x.comp ((down h a).comp (fst _ _)),
    (congrArg (fun q => Hom.comp q (down h a)) a.right).trans
      (Segment.fromPoint h a.y a.x (.id _)).symm,
    (congrArg (fun q => Hom.comp q (down h a)) a.left).symm,
    (Segment.toPoint h a.y a.x (.id _)).symm⟩

def rightSides : Edges (back h a).total h.total :=
  ⟨rev h a,a.f.comp (over (down h a) Line),a.y.comp ((down h a).comp (fst _ _)),
    (Segment.toPoint h a.y a.x (.id _)).trans
      (congrArg (fun q => Hom.comp q (down h a)) a.left).symm,
    (Segment.fromPoint h a.y a.x (.id _)).symm,
    (congrArg (fun q => Hom.comp q (down h a)) a.right).symm⟩

abbrev lc := cell h (leftSides h a)
abbrev rc := cell h (rightSides h a)
abbrev L := (back h a).sigma (lc h a)
abbrev R := (back h a).sigma (rc h a)
abbrev both := (L h a).sigma ((R h a).pull (L h a).projection)

abbrev splitL := Telescope.associated (back h a).forget (lc h a).forget
abbrev splitR := Telescope.associated (back h a).forget (rc h a).forget
abbrev split := Telescope.associated (L h a).forget ((R h a).pull (L h a).projection).forget
abbrev fstL := (L h a).projection
abbrev fstR := (R h a).projection
abbrev pr := (both h a).projection
abbrev leftMap := ((R h a).pull (L h a).projection).projection.comp (split h a).hom
def rightMap : Hom (both h a).total (R h a).total :=
  Sec.extend (pr h a) ((fresh ((R h a).pull (L h a).projection).forget).pull (split h a).hom)

abbrev triangleL := read h (leftSides h a) (splitL h a).hom
abbrev triangleR := read h (rightSides h a) (splitR h a).hom
abbrev readL (z : Hom V (L h a).total) := read h (leftSides h a) ((splitL h a).hom.comp z)
abbrev readR (z : Hom V (R h a).total) := read h (rightSides h a) ((splitR h a).hom.comp z)
abbrev first (z : Hom V (both h a).total) := readL h a ((leftMap h a).comp z)
abbrev second (z : Hom V (both h a).total) := readR h a ((rightMap h a).comp z)
theorem inject {A C : Double.{u}} (s : Double.Equiv A C) {b c : Hom V A}
    (q : s.hom.comp b = s.hom.comp c) : b = c :=
  Hom.ext fun z => (s.left _).symm.trans ((congrArg s.inv.app (Hom.at q z)).trans (s.left _))

theorem leftExt {b c : Hom V (L h a).total} (p : (fstL h a).comp b = (fstL h a).comp c)
    (q : readL h a b = readL h a c) : b = c := by
  apply inject (splitL h a)
  apply injectAt h Segal.rimIn (leftSides h a).rim _ q
  apply injectAt h endIn (Pasting.ends a.y a.x)
  · exact p
  exact (restriction h (leftSides h a) ((splitL h a).hom.comp b)).2.1.symm.trans
    ((congrArg sideFace q).trans (restriction h (leftSides h a) ((splitL h a).hom.comp c)).2.1)

theorem rightExt {b c : Hom V (R h a).total} (p : (fstR h a).comp b = (fstR h a).comp c)
    (q : readR h a b = readR h a c) : b = c := by
  apply inject (splitR h a)
  apply injectAt h Segal.rimIn (rightSides h a).rim _ q
  apply injectAt h endIn (Pasting.ends a.y a.x)
  · exact p
  exact (restriction h (rightSides h a) ((splitR h a).hom.comp b)).1.symm.trans
    ((congrArg bottomFace q).trans (restriction h (rightSides h a) ((splitR h a).hom.comp c)).1)

theorem unique {b c : Hom V (both h a).total} (p : (pr h a).comp b = (pr h a).comp c)
    (q : first h a b = first h a c) (r : second h a b = second h a c) : b = c := by
  have k := leftExt h a (b := (leftMap h a).comp b) (c := (leftMap h a).comp c) p q
  have j := rightExt h a (b := (rightMap h a).comp b) (c := (rightMap h a).comp c) p r
  apply inject (split h a)
  exact Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at k z) (congrArg (fun w => w.val.2) (Hom.at j z)))

def assemble (b : Hom V (L h a).total) (c : Hom V (R h a).total)
    (p : (fstL h a).comp b = (fstR h a).comp c) : Hom V (both h a).total :=
  (split h a).inv.comp (Sec.extend b
    (p := (R h a).d.p) (a := (R h a).name.comp (fstL h a))
    ⟨(fresh (R h a).forget).map.comp c,((fresh (R h a).forget).pull c).lies.trans
      (congrArg (R h a).name.comp p.symm)⟩)

theorem atLeft (b : Hom V (L h a).total) (c : Hom V (R h a).total)
    (p : (fstL h a).comp b = (fstR h a).comp c) :
    (leftMap h a).comp (assemble h a b c p) = b := by
  exact congrArg ((R h a).pull (L h a).projection).projection.comp (show (split h a).hom.comp (assemble h a b c p) = _ from Hom.ext fun z => (split h a).right _)

theorem atRight (b : Hom V (L h a).total) (c : Hom V (R h a).total)
    (p : (fstL h a).comp b = (fstR h a).comp c) :
    (rightMap h a).comp (assemble h a b c p) = c :=
  Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at p z) rfl)


theorem existsPair (g : Hom V W) (s t : Hom (prod V Triangle) h.total)
    (l : bottomFace s = a.f.comp (over g Line)) (r : sideFace t = a.f.comp (over g Line))
    (ll : longFace s = a.x.comp (g.comp (fst V Line)))
    (rr : longFace t = a.y.comp (g.comp (fst V Line)))
    (i : src (sideFace s) = a.y.comp g) (j : tgt (sideFace s) = a.x.comp g)
    (k : src (bottomFace t) = a.y.comp g) (o : tgt (bottomFace t) = a.x.comp g) :
    ∃ z : Hom V (both h a).total, (pr h a).comp z = g ∧ first h a z = s ∧ second h a z = t := by
  let b := Segment.make h a.y a.x g (sideFace s) i j
  let c := Segment.make h a.y a.x g (bottomFace t) k o
  have le : fits (leftSides h a) b s :=
    ⟨l,(Segment.computes h a.y a.x g (sideFace s) i j).symm,ll⟩
  have re : fits (rightSides h a) c t :=
    ⟨(Segment.computes h a.y a.x g (bottomFace t) k o).symm,r,rr⟩
  let u := (splitL h a).inv.comp (realize h (leftSides h a) b s le)
  let v := (splitR h a).inv.comp (realize h (rightSides h a) c t re)
  have ru : (splitL h a).hom.comp u = realize h (leftSides h a) b s le :=
    Hom.ext fun z => (splitL h a).right _
  have rv : (splitR h a).hom.comp v = realize h (rightSides h a) c t re :=
    Hom.ext fun z => (splitR h a).right _
  have su : (fstL h a).comp u = g :=
    congrArg (fun k => (down h a).comp ((lc h a).projection.comp k)) ru
  have sv : (fstR h a).comp v = g :=
    congrArg (fun k => (down h a).comp ((rc h a).projection.comp k)) rv
  let j' := su.trans sv.symm
  refine ⟨assemble h a u v j',?_,?_,?_⟩
  · exact (congrArg (fstL h a).comp (atLeft h a u v j')).trans su
  · exact (congrArg (readL h a) (atLeft h a u v j')).trans
      ((congrArg (read h (leftSides h a)) ru).trans (recover h (leftSides h a) b s le))
  · exact (congrArg (readR h a) (atRight h a u v j')).trans
      ((congrArg (read h (rightSides h a)) rv).trans (recover h (rightSides h a) c t re))

end Arrow

end
end RSTT.Simplicial.Split.ClosedGeometry
