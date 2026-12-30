import RezkGeometry.Cells

/-! The reverse arrow in each factor is recovered by the remaining short face. -/
namespace RSTT.Simplicial.Split.Classified
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
open RSTT.RezkComparison RSTT.RezkComparison.Fillers
open Pasting External
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {X W V : Double.{u}} (h : IsReedyFibrant (obj X))

structure Arrow (W X : Double.{u}) where
  x : Hom W X
  y : Hom W X
  f : Pasting.Path W X
  left : src f = x
  right : tgt f = y

namespace Arrow
variable (a : Arrow W X)

abbrev back := edge h a.y a.x
abbrev down := (back h a).projection
abbrev rev := Pasting.Edge.read h a.y a.x (.id _)

def leftSides : Edges (back h a).total X :=
  ⟨a.f.comp (over (down h a) Line),rev h a,a.x.comp ((down h a).comp (fst _ _)),
    (congrArg (fun q => Hom.comp q (down h a)) a.right).trans
      (Pasting.Edge.fromPoint h a.y a.x (.id _)).symm,
    (congrArg (fun q => Hom.comp q (down h a)) a.left).symm,
    (Pasting.Edge.toPoint h a.y a.x (.id _)).symm⟩

def rightSides : Edges (back h a).total X :=
  ⟨rev h a,a.f.comp (over (down h a) Line),a.y.comp ((down h a).comp (fst _ _)),
    (Pasting.Edge.toPoint h a.y a.x (.id _)).trans
      (congrArg (fun q => Hom.comp q (down h a)) a.left).symm,
    (Pasting.Edge.fromPoint h a.y a.x (.id _)).symm,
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
  apply Pasting.inject h Segal.rimIn (leftSides h a).rim _ q
  apply Pasting.inject h endIn (Pasting.ends a.y a.x)
  · exact p
  exact (restriction h (leftSides h a) ((splitL h a).hom.comp b)).2.1.symm.trans
    ((congrArg sideFace q).trans (restriction h (leftSides h a) ((splitL h a).hom.comp c)).2.1)

theorem rightExt {b c : Hom V (R h a).total} (p : (fstR h a).comp b = (fstR h a).comp c)
    (q : readR h a b = readR h a c) : b = c := by
  apply inject (splitR h a)
  apply Pasting.inject h Segal.rimIn (rightSides h a).rim _ q
  apply Pasting.inject h endIn (Pasting.ends a.y a.x)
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

set_option maxHeartbeats 60000 in
theorem atLeft (b : Hom V (L h a).total) (c : Hom V (R h a).total)
    (p : (fstL h a).comp b = (fstR h a).comp c) :
    (leftMap h a).comp (assemble h a b c p) = b := by
  exact congrArg ((R h a).pull (L h a).projection).projection.comp (show (split h a).hom.comp (assemble h a b c p) = _ from Hom.ext fun z => (split h a).right _)

theorem atRight (b : Hom V (L h a).total) (c : Hom V (R h a).total)
    (p : (fstL h a).comp b = (fstR h a).comp c) :
    (rightMap h a).comp (assemble h a b c p) = c :=
  Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at p z) rfl)


end Arrow

end
end RSTT.Simplicial.Split.Classified
