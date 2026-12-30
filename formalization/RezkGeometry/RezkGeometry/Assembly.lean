import RezkGeometry.Legs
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

namespace Arrow
variable (a : Arrow W X)
set_option maxHeartbeats 85000 in
theorem existsPair (g : Hom V W) (s t : Hom (prod V Triangle) X)
    (l : bottomFace s = a.f.comp (over g Line)) (r : sideFace t = a.f.comp (over g Line))
    (ll : longFace s = a.x.comp (g.comp (fst V Line)))
    (rr : longFace t = a.y.comp (g.comp (fst V Line)))
    (i : src (sideFace s) = a.y.comp g) (j : tgt (sideFace s) = a.x.comp g)
    (k : src (bottomFace t) = a.y.comp g) (o : tgt (bottomFace t) = a.x.comp g) :
    ∃ z : Hom V (both h a).total, (pr h a).comp z = g ∧ first h a z = s ∧ second h a z = t := by
  let b := Pasting.Edge.make h a.y a.x g (sideFace s) i j
  let c := Pasting.Edge.make h a.y a.x g (bottomFace t) k o
  have le : fits (leftSides h a) b s :=
    ⟨l,(Pasting.Edge.computes h a.y a.x g (sideFace s) i j).symm,ll⟩
  have re : fits (rightSides h a) c t :=
    ⟨(Pasting.Edge.computes h a.y a.x g (bottomFace t) k o).symm,r,rr⟩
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
end RSTT.Simplicial.Split.Classified
