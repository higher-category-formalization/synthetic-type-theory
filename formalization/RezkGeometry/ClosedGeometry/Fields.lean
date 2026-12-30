import ClosedGeometry.Finite
import ClosedGeometry.Boundary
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

open Classified (B root)
open RSTT.RezkComparison RSTT.RezkComparison.Fillers
open External
variable {E : Double.{u}} {w : IsReedyFibrant (obj E)}
  {m : Nat} {Γ : Ctx sig 0 m} {e : Env (stage B) m W}
  {i j k : Fin m} {Y : Ty sig 0 m}
  {x y z : Hom W h.total}

variable (d : Arrow W h.total)

abbrev edgeVar (d : Arrow W h.total) (e : Env (stage B) m W) (k : Fin m) :=
  e.vars k = Tagged.Elem.mk (edge h d.x d.y).tag (curry (raw h d.f))

theorem reverseVar :
    Tagged.Elem.mk (Arrow.back h d).tag ((fresh (Arrow.back h d).forget).map) =
    Tagged.Elem.mk (edge h (d.y.comp (Arrow.down h d)) (d.x.comp (Arrow.down h d))).tag (curry (raw h (Arrow.rev h d))) :=
  congrArg (Tagged.Elem.mk (Arrow.back h d).tag) (curry_uncurry _).symm

theorem bothName (N : Named (@(Classified.model w).table) e Y (fam h W))
    (l : Legal (@(Classified.model w).table) Γ e)
    (t : Segal.Edge B Γ Y (.var i) (.var j) (.var k))
    (p : Vertex h e i d.x) (q : Vertex h e j d.y) (r : edgeVar h d e k) :
    Named (@(Classified.model w).table) e (Fillers.data Y (.var i) (.var j) (.var k)) (Arrow.both h d) := by
  let a := homForm t.tgt t.src
  let b := t.wk a
  let c := reverseEdge t
  let u := lineName h N l t.tgt t.src q p
  let y := l.snoc WF.nil u
  have p' := Vertex.wk h (Z := Arrow.back h d) p
  have q' := Vertex.wk h (Z := Arrow.back h d) q
  have u₁ : LineTerm h w (e.extend (Arrow.back h d)) (.var k.succ) (d.f.comp (over (Arrow.down h d) Line)) := by
    refine varLine h (N.shift WF.nil (Arrow.back h d)) y b p' q' ?_
    have j' := congrArg (fun z => Tagged.Elem.pull z (Arrow.down h d)) r
    exact j'.trans (congrArg (Tagged.Elem.mk (Arrow.back h d).tag) (by
      change (curry (raw h d.f)).comp (Arrow.down h d) = _
      apply uncurry_inj
      rw [uncurry_pre,uncurry_curry,uncurry_curry]
      rfl))
  have v : LineTerm h w (e.extend (Arrow.back h d)) (.var 0) (Arrow.rev h d) :=
    varLine h (N.shift WF.nil (Arrow.back h d)) y c q' p' (reverseVar h d)
  have g := cellName h (N.shift WF.nil (Arrow.back h d)) y b c (idEdge b.src) (Arrow.leftSides h d) u₁ v (idLine h (N.shift WF.nil (Arrow.back h d)) y b.src p')
  have f := cellName h (N.shift WF.nil (Arrow.back h d)) y c b (idEdge b.tgt) (Arrow.rightSides h d) v u₁ (idLine h (N.shift WF.nil (Arrow.back h d)) y b.tgt q')
  have z : Named (@(Classified.model w).table) e (rdata Y (.var i) (.var j) (.var k)) (Arrow.R h d) :=
    .sigma u f
  exact .sigma (.sigma u g) (z.shift WF.nil (Arrow.L h d))

end
end RSTT.Simplicial.Split.ClosedGeometry
